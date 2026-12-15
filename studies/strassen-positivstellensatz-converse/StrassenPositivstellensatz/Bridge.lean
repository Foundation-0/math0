/-
Copyright (c) 2026 Ahraz Arifuddin.
Released under Apache 2.0 license.
-/
module

public import StrassenPositivstellensatz.Defs
public import StrassenPositivstellensatz.SumOrGapStrassenBraid

@[expose] public section

/-!
# Exact Bridge from Constructive Internal `RatQ` Proofs to Public `Init` `Rat` Interface

Connects the constructive internal development in `StrassenPositivstellensatz.*` (which uses
zero `Classical.choice` and an explicit unreduced rational type `RatQ`) to the public pure-`Init`
specification in `StrassenPositivstellensatz.Defs` / `Challenge.lean` (which exposes standard
Lean `Rat`, `Int`, `Nat`, `Fin`, and `Bool` with zero custom-type trust gap).
-/

namespace StrassenBridge

open StrassenPositivstellensatz (RatQ)
abbrev SC := StrassenConverse.TensorProfile

/-! ## Section 1: Ordered-Field Isomorphism `RatQ ≃ Rat` -/

def ofRatQ (q : RatQ) : Rat := mkRat q.num q.den

def toRatQ (q : Rat) : RatQ := ⟨q.num, q.den, q.den_pos⟩

private theorem den_ne_zero (q : RatQ) : q.den ≠ 0 := Nat.ne_of_gt q.den_pos

theorem ofRatQ_eq_iff (a b : RatQ) : ofRatQ a = ofRatQ b ↔ RatQ.eqv a b := by
  unfold ofRatQ RatQ.eqv
  exact Rat.mkRat_eq_iff (den_ne_zero a) (den_ne_zero b)

theorem ofRatQ_toRatQ (q : Rat) : ofRatQ (toRatQ q) = q :=
  Rat.mkRat_self q

theorem toRatQ_ofRatQ (q : RatQ) : RatQ.eqv (toRatQ (ofRatQ q)) q :=
  (ofRatQ_eq_iff (toRatQ (ofRatQ q)) q).mp (ofRatQ_toRatQ (ofRatQ q))

theorem toRatQ_eqv_iff (a b : Rat) : RatQ.eqv (toRatQ a) (toRatQ b) ↔ a = b := by
  rw [← ofRatQ_eq_iff, ofRatQ_toRatQ, ofRatQ_toRatQ]

theorem ofRatQ_zero : ofRatQ RatQ.zero = (0 : Rat) := by decide

theorem ofRatQ_one : ofRatQ RatQ.one = (1 : Rat) := by decide

theorem ofRatQ_ofInt (z : Int) : ofRatQ (RatQ.ofInt z) = (z : Rat) := by
  unfold ofRatQ RatQ.ofInt
  exact Rat.mkRat_one z

theorem ofRatQ_ofNat (n : Nat) : ofRatQ (RatQ.ofNat n) = (n : Rat) := by
  unfold ofRatQ RatQ.ofNat
  rw [Rat.mkRat_one, Rat.intCast_natCast]

theorem ofRatQ_add (a b : RatQ) : ofRatQ (RatQ.add a b) = ofRatQ a + ofRatQ b := by
  unfold ofRatQ RatQ.add
  exact (Rat.mkRat_add_mkRat a.num b.num (den_ne_zero a) (den_ne_zero b)).symm

theorem ofRatQ_neg (a : RatQ) : ofRatQ (RatQ.neg a) = -ofRatQ a := by
  unfold ofRatQ RatQ.neg
  exact (Rat.neg_mkRat a.num a.den).symm

theorem ofRatQ_sub (a b : RatQ) : ofRatQ (RatQ.sub a b) = ofRatQ a - ofRatQ b := by
  unfold RatQ.sub
  rw [ofRatQ_add, ofRatQ_neg, Rat.sub_eq_add_neg]

theorem ofRatQ_mul (a b : RatQ) : ofRatQ (RatQ.mul a b) = ofRatQ a * ofRatQ b := by
  unfold ofRatQ RatQ.mul
  exact (Rat.mkRat_mul_mkRat a.num b.num a.den b.den).symm

theorem ofRatQ_pow (a : RatQ) : ∀ n : Nat, ofRatQ (RatQ.pow a n) = (ofRatQ a) ^ n
  | 0 => by simp [RatQ.pow, ofRatQ_one]
  | n + 1 => by
    change ofRatQ (RatQ.mul (RatQ.pow a n) a) = (ofRatQ a) ^ (n + 1)
    rw [ofRatQ_mul, ofRatQ_pow a n]
    exact (Rat.pow_succ (ofRatQ a) n).symm

theorem toRatQ_zero : RatQ.eqv (toRatQ 0) RatQ.zero := by
  rw [← ofRatQ_eq_iff, ofRatQ_toRatQ, ofRatQ_zero]

theorem toRatQ_one : RatQ.eqv (toRatQ 1) RatQ.one := by
  rw [← ofRatQ_eq_iff, ofRatQ_toRatQ, ofRatQ_one]

theorem toRatQ_add (a b : Rat) : RatQ.eqv (toRatQ (a + b)) (RatQ.add (toRatQ a) (toRatQ b)) := by
  rw [← ofRatQ_eq_iff, ofRatQ_toRatQ, ofRatQ_add, ofRatQ_toRatQ, ofRatQ_toRatQ]

theorem toRatQ_mul (a b : Rat) : RatQ.eqv (toRatQ (a * b)) (RatQ.mul (toRatQ a) (toRatQ b)) := by
  rw [← ofRatQ_eq_iff, ofRatQ_toRatQ, ofRatQ_mul, ofRatQ_toRatQ, ofRatQ_toRatQ]

private theorem int_mul_le_iff_pos {x y k : Int} (hk : 0 < k) : x * k ≤ y * k ↔ x ≤ y := by
  constructor
  · intro h
    if hle : x ≤ y then exact hle
    else
      have hgt : y < x := by omega
      have : y * k < x * k := Int.mul_lt_mul_of_pos_right hgt hk
      omega
  · intro h
    exact Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hk)

private theorem int_mul_lt_iff_pos {x y k : Int} (hk : 0 < k) : x * k < y * k ↔ x < y := by
  constructor
  · intro h
    if hlt : x < y then exact hlt
    else
      have hge : y ≤ x := by omega
      have : y * k ≤ x * k := Int.mul_le_mul_of_nonneg_right hge (Int.le_of_lt hk)
      omega
  · intro h
    exact Int.mul_lt_mul_of_pos_right h hk

theorem ofRatQ_le_iff (a b : RatQ) : ofRatQ a ≤ ofRatQ b ↔ RatQ.le a b := by
  rw [Rat.le_iff]
  unfold RatQ.le
  have ha : (ofRatQ a).num * (a.den : Int) = a.num * ((ofRatQ a).den : Int) := toRatQ_ofRatQ a
  have hb : (ofRatQ b).num * (b.den : Int) = b.num * ((ofRatQ b).den : Int) := toRatQ_ofRatQ b
  have hk1 : (0 : Int) < (a.den : Int) * (b.den : Int) :=
    Int.mul_pos (Int.natCast_pos.mpr a.den_pos) (Int.natCast_pos.mpr b.den_pos)
  have hk2 : (0 : Int) < ((ofRatQ a).den : Int) * ((ofRatQ b).den : Int) :=
    Int.mul_pos (Int.natCast_pos.mpr (ofRatQ a).den_pos) (Int.natCast_pos.mpr (ofRatQ b).den_pos)
  have hlhs : ((ofRatQ a).num * ((ofRatQ b).den : Int)) * ((a.den : Int) * (b.den : Int)) =
      (a.num * (b.den : Int)) * (((ofRatQ a).den : Int) * ((ofRatQ b).den : Int)) := by
    calc ((ofRatQ a).num * ((ofRatQ b).den : Int)) * ((a.den : Int) * (b.den : Int))
        = ((ofRatQ a).num * (a.den : Int)) * (((ofRatQ b).den : Int) * (b.den : Int)) := by
            simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      _ = (a.num * ((ofRatQ a).den : Int)) * (((ofRatQ b).den : Int) * (b.den : Int)) := by
            rw [ha]
      _ = (a.num * (b.den : Int)) * (((ofRatQ a).den : Int) * ((ofRatQ b).den : Int)) := by
            simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have hrhs : ((ofRatQ b).num * ((ofRatQ a).den : Int)) * ((a.den : Int) * (b.den : Int)) =
      (b.num * (a.den : Int)) * (((ofRatQ a).den : Int) * ((ofRatQ b).den : Int)) := by
    calc ((ofRatQ b).num * ((ofRatQ a).den : Int)) * ((a.den : Int) * (b.den : Int))
        = ((ofRatQ b).num * (b.den : Int)) * (((ofRatQ a).den : Int) * (a.den : Int)) := by
            simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      _ = (b.num * ((ofRatQ b).den : Int)) * (((ofRatQ a).den : Int) * (a.den : Int)) := by
            rw [hb]
      _ = (b.num * (a.den : Int)) * (((ofRatQ a).den : Int) * ((ofRatQ b).den : Int)) := by
            simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  rw [← int_mul_le_iff_pos hk1, hlhs, hrhs, int_mul_le_iff_pos hk2]

theorem ofRatQ_lt_iff (a b : RatQ) : ofRatQ a < ofRatQ b ↔ RatQ.lt a b := by
  rw [Rat.lt_iff]
  unfold RatQ.lt
  have ha : (ofRatQ a).num * (a.den : Int) = a.num * ((ofRatQ a).den : Int) := toRatQ_ofRatQ a
  have hb : (ofRatQ b).num * (b.den : Int) = b.num * ((ofRatQ b).den : Int) := toRatQ_ofRatQ b
  have hk1 : (0 : Int) < (a.den : Int) * (b.den : Int) :=
    Int.mul_pos (Int.natCast_pos.mpr a.den_pos) (Int.natCast_pos.mpr b.den_pos)
  have hk2 : (0 : Int) < ((ofRatQ a).den : Int) * ((ofRatQ b).den : Int) :=
    Int.mul_pos (Int.natCast_pos.mpr (ofRatQ a).den_pos) (Int.natCast_pos.mpr (ofRatQ b).den_pos)
  have hlhs : ((ofRatQ a).num * ((ofRatQ b).den : Int)) * ((a.den : Int) * (b.den : Int)) =
      (a.num * (b.den : Int)) * (((ofRatQ a).den : Int) * ((ofRatQ b).den : Int)) := by
    calc ((ofRatQ a).num * ((ofRatQ b).den : Int)) * ((a.den : Int) * (b.den : Int))
        = ((ofRatQ a).num * (a.den : Int)) * (((ofRatQ b).den : Int) * (b.den : Int)) := by
            simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      _ = (a.num * ((ofRatQ a).den : Int)) * (((ofRatQ b).den : Int) * (b.den : Int)) := by
            rw [ha]
      _ = (a.num * (b.den : Int)) * (((ofRatQ a).den : Int) * ((ofRatQ b).den : Int)) := by
            simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have hrhs : ((ofRatQ b).num * ((ofRatQ a).den : Int)) * ((a.den : Int) * (b.den : Int)) =
      (b.num * (a.den : Int)) * (((ofRatQ a).den : Int) * ((ofRatQ b).den : Int)) := by
    calc ((ofRatQ b).num * ((ofRatQ a).den : Int)) * ((a.den : Int) * (b.den : Int))
        = ((ofRatQ b).num * (b.den : Int)) * (((ofRatQ a).den : Int) * (a.den : Int)) := by
            simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      _ = (b.num * ((ofRatQ b).den : Int)) * (((ofRatQ a).den : Int) * (a.den : Int)) := by
            rw [hb]
      _ = (b.num * (a.den : Int)) * (((ofRatQ a).den : Int) * ((ofRatQ b).den : Int)) := by
            simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  rw [← int_mul_lt_iff_pos hk1, hlhs, hrhs, int_mul_lt_iff_pos hk2]

theorem toRatQ_le_iff (a b : Rat) : RatQ.le (toRatQ a) (toRatQ b) ↔ a ≤ b := by
  rw [← ofRatQ_le_iff, ofRatQ_toRatQ, ofRatQ_toRatQ]

theorem toRatQ_lt_iff (a b : Rat) : RatQ.lt (toRatQ a) (toRatQ b) ↔ a < b := by
  rw [← ofRatQ_lt_iff, ofRatQ_toRatQ, ofRatQ_toRatQ]

theorem ofRatQ_sumFin : ∀ {k : Nat} (f : Fin k → RatQ),
    ofRatQ (RatQ.sumFin k f) = StrassenConverse.sumFin (fun i => ofRatQ (f i))
  | 0, _ => ofRatQ_zero
  | n + 1, f => by
    change ofRatQ (RatQ.add (RatQ.sumFin n (fun i => f i.castSucc)) (f (Fin.last n))) =
      StrassenConverse.sumFin (fun i => ofRatQ (f i.castSucc)) + ofRatQ (f (Fin.last n))
    rw [ofRatQ_add, ofRatQ_sumFin]

theorem ofRatQ_dotFin {k : Nat} (a b : Fin k → RatQ) :
    ofRatQ (RatQ.dotFin k a b) = StrassenConverse.dotRat (fun i => ofRatQ (a i)) (fun i => ofRatQ (b i)) := by
  unfold RatQ.dotFin StrassenConverse.dotRat
  rw [ofRatQ_sumFin]
  have hfn : (fun i => ofRatQ (RatQ.mul (a i) (b i))) = (fun i => ofRatQ (a i) * ofRatQ (b i)) := by
    funext i; exact ofRatQ_mul (a i) (b i)
  rw [hfn]

theorem sumFin_toRatQ {k : Nat} (f : Fin k → Rat) :
    ofRatQ (RatQ.sumFin k (fun i => toRatQ (f i))) = StrassenConverse.sumFin f := by
  rw [ofRatQ_sumFin]
  have hfn : (fun i => ofRatQ (toRatQ (f i))) = f := by
    funext i; exact ofRatQ_toRatQ (f i)
  rw [hfn]

theorem dotRat_toRatQ {k : Nat} (a b : Fin k → Rat) :
    ofRatQ (RatQ.dotFin k (fun i => toRatQ (a i)) (fun i => toRatQ (b i))) = StrassenConverse.dotRat a b := by
  rw [ofRatQ_dotFin]
  have ha : (fun i => ofRatQ (toRatQ (a i))) = a := by funext i; exact ofRatQ_toRatQ (a i)
  have hb : (fun i => ofRatQ (toRatQ (b i))) = b := by funext i; exact ofRatQ_toRatQ (b i)
  rw [ha, hb]

theorem sumNat_eq : ∀ {k : Nat} (f : Fin k → Nat),
    StrassenConverse.sumNat f = StrassenPositivstellensatz.sumNat k f
  | 0, _ => rfl
  | n + 1, f => by
    change StrassenConverse.sumNat (fun i => f i.castSucc) + f (Fin.last n) =
      StrassenPositivstellensatz.sumNat n (fun i => f i.castSucc) + f (Fin.last n)
    rw [sumNat_eq]

theorem sumInt_eq : ∀ {k : Nat} (f : Fin k → Int),
    StrassenConverse.sumInt f = StrassenPositivstellensatz.sumIntFin k f
  | 0, _ => rfl
  | n + 1, f => by
    change StrassenConverse.sumInt (fun i => f i.castSucc) + f (Fin.last n) =
      StrassenPositivstellensatz.sumIntFin n (fun i => f i.castSucc) + f (Fin.last n)
    rw [sumInt_eq]

theorem ofRatQ_dotNatRat {k : Nat} (x : Fin k → Nat) (w : Fin k → RatQ) :
    ofRatQ (StrassenPositivstellensatz.dotNatRat k x w) =
      StrassenConverse.dotNatRat x (fun j => ofRatQ (w j)) := by
  unfold StrassenPositivstellensatz.dotNatRat StrassenConverse.dotNatRat
  rw [ofRatQ_dotFin]
  unfold StrassenConverse.dotRat
  have hfn : (fun j => ofRatQ (RatQ.ofNat (x j)) * ofRatQ (w j)) =
      (fun j => ((x j : Nat) : Rat) * ofRatQ (w j)) := by
    funext j; rw [ofRatQ_ofNat]
  rw [hfn]

/-! ## Section 2: General Preordered Semiring & Soundness Theorems -/

def toZ2 (x : StrassenConverse.Z2Semiring) : StrassenPositivstellensatz.Z2Semiring :=
  ⟨x.even, x.odd⟩

def ofZ2 (x : StrassenPositivstellensatz.Z2Semiring) : StrassenConverse.Z2Semiring :=
  ⟨x.even, x.odd⟩

theorem ofZ2_toZ2 (x : StrassenConverse.Z2Semiring) : ofZ2 (toZ2 x) = x := rfl
theorem toZ2_ofZ2 (x : StrassenPositivstellensatz.Z2Semiring) : toZ2 (ofZ2 x) = x := rfl

theorem toZ2_pow (x : StrassenConverse.Z2Semiring) :
    ∀ n : Nat, toZ2 (StrassenConverse.Z2Semiring.ops.pow x n) =
      StrassenPositivstellensatz.Z2Semiring.semiring.pow (toZ2 x) n
  | 0 => rfl
  | n + 1 => by
    change StrassenPositivstellensatz.Z2Semiring.mul
      (toZ2 (StrassenConverse.Z2Semiring.ops.pow x n)) (toZ2 x) =
      StrassenPositivstellensatz.Z2Semiring.mul
      (StrassenPositivstellensatz.Z2Semiring.semiring.pow (toZ2 x) n) (toZ2 x)
    rw [toZ2_pow x n]

def toTP (x : StrassenConverse.TensorProfile) : StrassenPositivstellensatz.TensorProfile :=
  ⟨x.r1, x.r2, x.r3, x.rankBound⟩

def ofTP (x : StrassenPositivstellensatz.TensorProfile) : StrassenConverse.TensorProfile :=
  ⟨x.r1, x.r2, x.r3, x.rankBound⟩

theorem ofTP_toTP (x : StrassenConverse.TensorProfile) : ofTP (toTP x) = x := rfl
theorem toTP_ofTP (x : StrassenPositivstellensatz.TensorProfile) : toTP (ofTP x) = x := rfl

theorem toTP_smul (k : Nat) (x : StrassenConverse.TensorProfile) :
    toTP (StrassenConverse.TensorProfile.ops.smul k x) =
      StrassenPositivstellensatz.TensorProfile.smul k (toTP x) := by
  rw [← StrassenPositivstellensatz.TensorProfile.semiring_smul_eq (toTP x) k]
  induction k with
  | zero => rfl
  | succ n ih =>
    change StrassenPositivstellensatz.TensorProfile.add
      (toTP (StrassenConverse.TensorProfile.ops.smul n x)) (toTP x) =
      StrassenPositivstellensatz.TensorProfile.add
      (StrassenPositivstellensatz.TensorProfile.semiring.smul n (toTP x)) (toTP x)
    rw [ih]

theorem toTP_pow (x : StrassenConverse.TensorProfile) :
    ∀ n : Nat, toTP (StrassenConverse.TensorProfile.ops.pow x n) =
      StrassenPositivstellensatz.TensorProfile.pow (toTP x) n
  | 0 => rfl
  | n + 1 => by
    change StrassenPositivstellensatz.TensorProfile.mul
      (toTP (StrassenConverse.TensorProfile.ops.pow x n)) (toTP x) =
      StrassenPositivstellensatz.TensorProfile.mul
      (StrassenPositivstellensatz.TensorProfile.pow (toTP x) n) (toTP x)
    rw [toTP_pow x n]

theorem toTP_sumProfile : ∀ {m : Nat} (f : Fin m → StrassenConverse.TensorProfile),
    toTP (StrassenConverse.TensorProfile.sumProfile f) =
      StrassenPositivstellensatz.TensorProfile.sumProfile m (fun k => toTP (f k))
  | 0, _ => rfl
  | m + 1, f => by
    change StrassenPositivstellensatz.TensorProfile.add
      (toTP (StrassenConverse.TensorProfile.sumProfile (fun k => f k.castSucc))) (toTP (f (Fin.last m))) =
      StrassenPositivstellensatz.TensorProfile.add
      (StrassenPositivstellensatz.TensorProfile.sumProfile m (fun k => toTP (f k.castSucc))) (toTP (f (Fin.last m)))
    rw [toTP_sumProfile]

theorem toTP_coord (x : StrassenConverse.TensorProfile) (j : Fin 4) :
    x.coord j = (toTP x).coordVec j := by
  match j with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl

theorem concrete_semirings_valid :
    StrassenConverse.IsPreorderedCommSemiring StrassenConverse.Z2Semiring.ops ∧
    StrassenConverse.IsPreorderedCommSemiring StrassenConverse.TensorProfile.ops := by
  constructor
  · exact {
      add_assoc := fun a b c => congrArg ofZ2 (StrassenPositivstellensatz.Z2Semiring.semiring.add_assoc (toZ2 a) (toZ2 b) (toZ2 c))
      add_comm := fun a b => congrArg ofZ2 (StrassenPositivstellensatz.Z2Semiring.semiring.add_comm (toZ2 a) (toZ2 b))
      zero_add := fun a => congrArg ofZ2 (StrassenPositivstellensatz.Z2Semiring.semiring.zero_add (toZ2 a))
      mul_assoc := fun a b c => congrArg ofZ2 (StrassenPositivstellensatz.Z2Semiring.semiring.mul_assoc (toZ2 a) (toZ2 b) (toZ2 c))
      mul_comm := fun a b => congrArg ofZ2 (StrassenPositivstellensatz.Z2Semiring.semiring.mul_comm (toZ2 a) (toZ2 b))
      one_mul := fun a => congrArg ofZ2 (StrassenPositivstellensatz.Z2Semiring.semiring.one_mul (toZ2 a))
      zero_mul := fun a => congrArg ofZ2 (StrassenPositivstellensatz.Z2Semiring.semiring.zero_mul (toZ2 a))
      left_distrib := fun a b c => congrArg ofZ2 (StrassenPositivstellensatz.Z2Semiring.semiring.left_distrib (toZ2 a) (toZ2 b) (toZ2 c))
      le_refl := fun a => StrassenPositivstellensatz.Z2Semiring.semiring.le_refl (toZ2 a)
      le_trans := fun {a b c} h1 h2 =>
        StrassenPositivstellensatz.Z2Semiring.semiring.le_trans (a := toZ2 a) (b := toZ2 b) (c := toZ2 c) h1 h2
      add_le_add := fun {a b c d} h1 h2 =>
        StrassenPositivstellensatz.Z2Semiring.semiring.add_le_add (a := toZ2 a) (b := toZ2 b) (c := toZ2 c) (d := toZ2 d) h1 h2
      mul_le_mul := fun {a b c d} h1 h2 =>
        StrassenPositivstellensatz.Z2Semiring.semiring.mul_le_mul (a := toZ2 a) (b := toZ2 b) (c := toZ2 c) (d := toZ2 d) h1 h2
    }
  · exact {
      add_assoc := fun a b c => congrArg ofTP (StrassenPositivstellensatz.TensorProfile.semiring.add_assoc (toTP a) (toTP b) (toTP c))
      add_comm := fun a b => congrArg ofTP (StrassenPositivstellensatz.TensorProfile.semiring.add_comm (toTP a) (toTP b))
      zero_add := fun a => congrArg ofTP (StrassenPositivstellensatz.TensorProfile.semiring.zero_add (toTP a))
      mul_assoc := fun a b c => congrArg ofTP (StrassenPositivstellensatz.TensorProfile.semiring.mul_assoc (toTP a) (toTP b) (toTP c))
      mul_comm := fun a b => congrArg ofTP (StrassenPositivstellensatz.TensorProfile.semiring.mul_comm (toTP a) (toTP b))
      one_mul := fun a => congrArg ofTP (StrassenPositivstellensatz.TensorProfile.semiring.one_mul (toTP a))
      zero_mul := fun a => congrArg ofTP (StrassenPositivstellensatz.TensorProfile.semiring.zero_mul (toTP a))
      left_distrib := fun a b c => congrArg ofTP (StrassenPositivstellensatz.TensorProfile.semiring.left_distrib (toTP a) (toTP b) (toTP c))
      le_refl := fun a => StrassenPositivstellensatz.TensorProfile.semiring.le_refl (toTP a)
      le_trans := fun {a b c} h1 h2 =>
        StrassenPositivstellensatz.TensorProfile.semiring.le_trans (a := toTP a) (b := toTP b) (c := toTP c) h1 h2
      add_le_add := fun {a b c d} h1 h2 =>
        StrassenPositivstellensatz.TensorProfile.semiring.add_le_add (a := toTP a) (b := toTP b) (c := toTP c) (d := toTP d) h1 h2
      mul_le_mul := fun {a b c d} h1 h2 =>
        StrassenPositivstellensatz.TensorProfile.semiring.mul_le_mul (a := toTP a) (b := toTP b) (c := toTP c) (d := toTP d) h1 h2
    }

private theorem map_pow_toRatQ {α : Type} {S : StrassenConverse.PreorderedSemiringOps α}
    (φ : StrassenConverse.RatSpectralPoint S) (a : α) :
    ∀ n : Nat, RatQ.eqv (toRatQ (φ.eval (S.pow a n))) (RatQ.pow (toRatQ (φ.eval a)) n)
  | 0 => by
    change RatQ.eqv (toRatQ (φ.eval S.one)) RatQ.one
    rw [φ.map_one]
    exact toRatQ_one
  | n + 1 => by
    change RatQ.eqv (toRatQ (φ.eval (S.mul (S.pow a n) a))) (RatQ.mul (RatQ.pow (toRatQ (φ.eval a)) n) (toRatQ (φ.eval a)))
    rw [φ.map_mul]
    exact RatQ.eqv_trans (toRatQ_mul _ _)
      (RatQ.mul_congr (map_pow_toRatQ φ a n) (RatQ.eqv_refl _))

theorem catalytic_obstruction_sound {α : Type} {S : StrassenConverse.PreorderedSemiringOps α}
    (φ : StrassenConverse.RatSpectralPoint S) {x y z : α}
    (hcat : S.le (S.mul x z) (S.mul y z))
    (hz : 0 < φ.eval z) : φ.eval x ≤ φ.eval y := by
  have h1 : RatQ.le (toRatQ (φ.eval (S.mul x z))) (toRatQ (φ.eval (S.mul y z))) :=
    (toRatQ_le_iff _ _).mpr (φ.monotone hcat)
  rw [φ.map_mul, φ.map_mul] at h1
  have h2 : RatQ.le (RatQ.mul (toRatQ (φ.eval x)) (toRatQ (φ.eval z)))
                    (RatQ.mul (toRatQ (φ.eval y)) (toRatQ (φ.eval z))) :=
    RatQ.le_of_eqv_right (toRatQ_mul _ _) (RatQ.le_of_eqv_left (toRatQ_mul _ _) h1)
  have hz' : RatQ.lt RatQ.zero (toRatQ (φ.eval z)) :=
    RatQ.lt_of_eqv_left toRatQ_zero ((toRatQ_lt_iff _ _).mpr hz)
  exact (toRatQ_le_iff _ _).mp (RatQ.le_of_mul_le_mul_right hz' h2)

theorem single_power_catalyst_sound {α : Type} {S : StrassenConverse.PreorderedSemiringOps α}
    (φ : StrassenConverse.RatSpectralPoint S) {x y z : α} {n : Nat} (hn : 1 ≤ n)
    (hpow : S.le (S.mul (S.pow x n) z) (S.mul (S.pow y n) z))
    (hz : 0 < φ.eval z) : φ.eval x ≤ φ.eval y := by
  have hpow_le : RatQ.le (toRatQ (φ.eval (S.pow x n))) (toRatQ (φ.eval (S.pow y n))) :=
    (toRatQ_le_iff _ _).mpr (catalytic_obstruction_sound φ hpow hz)
  have hq : RatQ.le (RatQ.pow (toRatQ (φ.eval x)) n) (RatQ.pow (toRatQ (φ.eval y)) n) :=
    RatQ.le_of_eqv_right (map_pow_toRatQ φ y n)
      (RatQ.le_of_eqv_left (map_pow_toRatQ φ x n) hpow_le)
  have hx_nn : RatQ.le RatQ.zero (toRatQ (φ.eval x)) :=
    RatQ.le_of_eqv_left toRatQ_zero ((toRatQ_le_iff _ _).mpr (φ.nonneg x))
  have hy_nn : RatQ.le RatQ.zero (toRatQ (φ.eval y)) :=
    RatQ.le_of_eqv_left toRatQ_zero ((toRatQ_le_iff _ _).mpr (φ.nonneg y))
  exact (toRatQ_le_iff _ _).mp (RatQ.le_of_pow_le_pow_nonneg hx_nn hy_nn hn hq)

theorem asymptotic_amortization_sound {α : Type} {S : StrassenConverse.PreorderedSemiringOps α}
    (φ : StrassenConverse.RatSpectralPoint S) {x y z w : α} (hz : 0 < φ.eval z)
    (hamort : ∀ n : Nat, 1 ≤ n → S.le (S.mul (S.pow x n) z) (S.mul (S.pow y n) w)) :
    φ.eval x ≤ φ.eval y := by
  let qx := toRatQ (φ.eval x)
  let qy := toRatQ (φ.eval y)
  let qz := toRatQ (φ.eval z)
  let qw := toRatQ (φ.eval w)
  have hqz : RatQ.lt RatQ.zero qz := RatQ.lt_of_eqv_left toRatQ_zero ((toRatQ_lt_iff _ _).mpr hz)
  have hqy_nn : RatQ.le RatQ.zero qy := RatQ.le_of_eqv_left toRatQ_zero ((toRatQ_le_iff _ _).mpr (φ.nonneg y))
  have hqw_nn : RatQ.le RatQ.zero qw := RatQ.le_of_eqv_left toRatQ_zero ((toRatQ_le_iff _ _).mpr (φ.nonneg w))
  have hamortQ : ∀ n : Nat, 1 ≤ n → RatQ.le (RatQ.mul (RatQ.pow qx n) qz) (RatQ.mul (RatQ.pow qy n) qw) := by
    intro n hn
    have h1 := (toRatQ_le_iff _ _).mpr (φ.monotone (hamort n hn))
    rw [φ.map_mul, φ.map_mul] at h1
    have hL : RatQ.eqv (toRatQ (φ.eval (S.pow x n) * φ.eval z)) (RatQ.mul (RatQ.pow qx n) qz) :=
      RatQ.eqv_trans (toRatQ_mul _ _) (RatQ.mul_congr (map_pow_toRatQ φ x n) (RatQ.eqv_refl _))
    have hR : RatQ.eqv (toRatQ (φ.eval (S.pow y n) * φ.eval w)) (RatQ.mul (RatQ.pow qy n) qw) :=
      RatQ.eqv_trans (toRatQ_mul _ _) (RatQ.mul_congr (map_pow_toRatQ φ y n) (RatQ.eqv_refl _))
    exact RatQ.le_of_eqv_right hR (RatQ.le_of_eqv_left hL h1)
  suffices hle : RatQ.le qx qy from (toRatQ_le_iff _ _).mp hle
  if h : RatQ.le qx qy then
    exact h
  else
    exfalso
    have hlt : RatQ.lt qy qx := RatQ.lt_of_not_le h
    if hy0 : RatQ.eqv qy RatQ.zero then
      have h1 := hamortQ 1 (Nat.le_refl 1)
      have hx_pos : RatQ.lt RatQ.zero qx := RatQ.lt_of_eqv_left hy0 hlt
      have hL : RatQ.eqv (RatQ.mul (RatQ.pow qx 1) qz) (RatQ.mul qx qz) :=
        RatQ.mul_congr (RatQ.one_mul qx) (RatQ.eqv_refl _)
      have hR : RatQ.eqv (RatQ.mul (RatQ.pow qy 1) qw) RatQ.zero :=
        RatQ.eqv_trans (RatQ.mul_congr (RatQ.eqv_trans (RatQ.one_mul qy) hy0) (RatQ.eqv_refl _))
          (RatQ.zero_mul qw)
      have hle0 : RatQ.le (RatQ.mul qx qz) RatQ.zero := RatQ.le_of_eqv_right hR (RatQ.le_of_eqv_left hL h1)
      have hgt0 : RatQ.lt RatQ.zero (RatQ.mul qx qz) := RatQ.mul_pos hx_pos hqz
      exact RatQ.not_le_of_lt hgt0 hle0
    else
      have hy_pos : RatQ.lt RatQ.zero qy := by
        have hyn : 0 ≤ qy.num := (RatQ.nonneg_iff_num_nonneg _).mp hqy_nn
        have hyne : qy.num ≠ 0 := fun h0 => hy0 ((RatQ.eqv_zero_iff_num_zero _).mpr h0)
        exact (RatQ.pos_iff_num_pos _).mpr (by omega)
      let d : RatQ := RatQ.div (RatQ.sub qx qy) qy
      let B : RatQ := RatQ.div qw qz
      have hd_pos : RatQ.lt RatQ.zero d :=
        RatQ.mul_pos ((RatQ.sub_pos_iff_lt _ _).mpr hlt) (RatQ.inv_pos_of_pos hy_pos)
      have hB_nn : RatQ.le RatQ.zero B :=
        RatQ.div_nonneg hqw_nn (RatQ.le_of_lt hqz)
      rcases RatQ.archimedean_pow_gt hd_pos hB_nn with ⟨n, hn, hpow_gt⟩
      have h1d : RatQ.eqv (RatQ.add RatQ.one d) (RatQ.div qx qy) := by
        have h1 : RatQ.eqv RatQ.one (RatQ.div qy qy) :=
          RatQ.eqv_symm (RatQ.mul_inv_cancel hy0)
        have h2 := RatQ.eqv_trans
          (RatQ.add_congr h1 (RatQ.eqv_refl d))
          (RatQ.div_add_div_same qy (RatQ.sub qx qy) qy)
        have hnum : RatQ.eqv (RatQ.add qy (RatQ.sub qx qy)) qx :=
          RatQ.eqv_trans (RatQ.add_comm _ _) (RatQ.sub_add_cancel qx qy)
        exact RatQ.eqv_trans h2 (RatQ.div_congr hnum (RatQ.eqv_refl qy))
      have hpow_ratio : RatQ.eqv (RatQ.pow (RatQ.add RatQ.one d) n)
          (RatQ.mul (RatQ.pow qx n) (RatQ.pow (RatQ.inv qy) n)) :=
        RatQ.eqv_trans (RatQ.pow_congr h1d n) (RatQ.pow_mul_distrib qx (RatQ.inv qy) n)
      have hgt' : RatQ.lt B (RatQ.mul (RatQ.pow qx n) (RatQ.pow (RatQ.inv qy) n)) :=
        RatQ.lt_of_eqv_right hpow_ratio hpow_gt
      have hpy_pos : RatQ.lt RatQ.zero (RatQ.pow qy n) := RatQ.pow_pos hy_pos n
      have hfac_pos : RatQ.lt RatQ.zero (RatQ.mul qz (RatQ.pow qy n)) :=
        RatQ.mul_pos hqz hpy_pos
      have hmul_lt := RatQ.mul_lt_mul_of_pos_right hfac_pos hgt'
      have hz_ne : ¬ RatQ.eqv qz RatQ.zero := RatQ.ne_zero_of_pos hqz
      have hL : RatQ.eqv (RatQ.mul B (RatQ.mul qz (RatQ.pow qy n))) (RatQ.mul (RatQ.pow qy n) qw) :=
        RatQ.eqv_trans (RatQ.eqv_symm (RatQ.mul_assoc B qz (RatQ.pow qy n)))
          (RatQ.eqv_trans (RatQ.mul_congr (RatQ.div_mul_cancel hz_ne) (RatQ.eqv_refl _))
            (RatQ.mul_comm qw (RatQ.pow qy n)))
      have hinv_pow : RatQ.eqv (RatQ.mul (RatQ.pow (RatQ.inv qy) n) (RatQ.pow qy n)) RatQ.one := by
        have hp := RatQ.eqv_symm (RatQ.pow_mul_distrib (RatQ.inv qy) qy n)
        have h1 : RatQ.eqv (RatQ.pow (RatQ.mul (RatQ.inv qy) qy) n) (RatQ.pow RatQ.one n) :=
          RatQ.pow_congr (RatQ.inv_mul_cancel hy0) n
        have hone : ∀ k : Nat, RatQ.eqv (RatQ.pow RatQ.one k) RatQ.one := by
          intro k
          induction k with
          | zero => exact RatQ.eqv_refl RatQ.one
          | succ k ih => exact RatQ.eqv_trans (RatQ.mul_congr ih (RatQ.eqv_refl RatQ.one)) (RatQ.mul_one RatQ.one)
        exact RatQ.eqv_trans hp (RatQ.eqv_trans h1 (hone n))
      have hR : RatQ.eqv
          (RatQ.mul (RatQ.mul (RatQ.pow qx n) (RatQ.pow (RatQ.inv qy) n))
                    (RatQ.mul qz (RatQ.pow qy n)))
          (RatQ.mul (RatQ.pow qx n) qz) := by
        let Xn := RatQ.pow qx n
        let IYn := RatQ.pow (RatQ.inv qy) n
        let Yn := RatQ.pow qy n
        have e1 : RatQ.eqv (RatQ.mul (RatQ.mul Xn IYn) (RatQ.mul qz Yn))
            (RatQ.mul (RatQ.mul Xn qz) (RatQ.mul IYn Yn)) :=
          RatQ.eqv_trans (RatQ.mul_assoc Xn IYn (RatQ.mul qz Yn))
            (RatQ.eqv_trans (RatQ.mul_congr (RatQ.eqv_refl Xn)
              (RatQ.eqv_trans (RatQ.eqv_symm (RatQ.mul_assoc IYn qz Yn))
                (RatQ.eqv_trans (RatQ.mul_congr (RatQ.mul_comm IYn qz) (RatQ.eqv_refl Yn))
                  (RatQ.mul_assoc qz IYn Yn))))
              (RatQ.eqv_symm (RatQ.mul_assoc Xn qz (RatQ.mul IYn Yn))))
        exact RatQ.eqv_trans e1
          (RatQ.eqv_trans (RatQ.mul_congr (RatQ.eqv_refl _) hinv_pow) (RatQ.mul_one _))
      have hstrict : RatQ.lt (RatQ.mul (RatQ.pow qy n) qw) (RatQ.mul (RatQ.pow qx n) qz) :=
        RatQ.lt_of_eqv_right hR (RatQ.lt_of_eqv_left hL hmul_lt)
      exact RatQ.not_le_of_lt hstrict (hamortQ n hn)

/-! ## Section 3: Farkas Strong Dichotomy, Conic Duality, and Natural Cone Duality -/

private theorem farkasPrimal_iff {m n : Nat} (A : Fin m → Fin n → Rat) (b : Fin m → Rat) :
    StrassenConverse.FarkasPrimal A b ↔
      StrassenPositivstellensatz.FarkasPrimal (fun i j => toRatQ (A i j)) (fun i => toRatQ (b i)) := by
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨fun j => toRatQ (w j), fun i => ?_⟩
    rw [← ofRatQ_le_iff, dotRat_toRatQ, ofRatQ_toRatQ]
    exact hw i
  · rintro ⟨w, hw⟩
    refine ⟨fun j => ofRatQ (w j), fun i => ?_⟩
    have hi := (ofRatQ_le_iff _ _).mpr (hw i)
    rw [ofRatQ_dotFin, ofRatQ_toRatQ] at hi
    have hA : (fun j => ofRatQ (toRatQ (A i j))) = A i := by funext j; exact ofRatQ_toRatQ (A i j)
    rw [hA] at hi
    exact hi

private theorem farkasDual_iff {m n : Nat} (A : Fin m → Fin n → Rat) (b : Fin m → Rat) :
    StrassenConverse.FarkasDual A b ↔
      StrassenPositivstellensatz.FarkasDual (fun i j => toRatQ (A i j)) (fun i => toRatQ (b i)) := by
  constructor
  · rintro ⟨y, hnn, hzero, hlt⟩
    refine ⟨fun i => toRatQ (y i), ?_, ?_, ?_⟩
    · intro i
      rw [← ofRatQ_le_iff, ofRatQ_zero, ofRatQ_toRatQ]
      exact hnn i
    · intro j
      rw [← ofRatQ_eq_iff, ofRatQ_zero, ofRatQ_sumFin]
      have hfn : (fun i => ofRatQ (RatQ.mul (toRatQ (y i)) (toRatQ (A i j)))) = (fun i => y i * A i j) := by
        funext i; rw [ofRatQ_mul, ofRatQ_toRatQ, ofRatQ_toRatQ]
      rw [hfn]
      exact hzero j
    · rw [← ofRatQ_lt_iff, ofRatQ_zero, dotRat_toRatQ]
      exact hlt
  · rintro ⟨y, hnn, hzero, hlt⟩
    refine ⟨fun i => ofRatQ (y i), ?_, ?_, ?_⟩
    · intro i
      have hi := (ofRatQ_le_iff _ _).mpr (hnn i)
      rw [ofRatQ_zero] at hi
      exact hi
    · intro j
      have hj := (ofRatQ_eq_iff _ _).mpr (hzero j)
      rw [ofRatQ_zero, ofRatQ_sumFin] at hj
      have hfn : (fun i => ofRatQ (RatQ.mul (y i) (toRatQ (A i j)))) = (fun i => ofRatQ (y i) * A i j) := by
        funext i; rw [ofRatQ_mul, ofRatQ_toRatQ]
      rw [hfn] at hj
      exact hj
    · have hlt' := (ofRatQ_lt_iff _ _).mpr hlt
      rw [ofRatQ_zero, ofRatQ_dotFin] at hlt'
      have hb : (fun i => ofRatQ (toRatQ (b i))) = b := by funext i; exact ofRatQ_toRatQ (b i)
      rw [hb] at hlt'
      exact hlt'

theorem farkas_strong_dichotomy {m n : Nat} (A : Fin m → Fin n → Rat) (b : Fin m → Rat) :
    (StrassenConverse.FarkasPrimal A b ∨ StrassenConverse.FarkasDual A b) ∧
    ¬ (StrassenConverse.FarkasPrimal A b ∧ StrassenConverse.FarkasDual A b) := by
  rw [farkasPrimal_iff, farkasDual_iff]
  exact ⟨StrassenPositivstellensatz.farkas_strong_dichotomy _ _,
    fun ⟨hp, hd⟩ => StrassenPositivstellensatz.farkas_weak_duality hp hd⟩

theorem farkas_iff_not_dual {m n : Nat} (A : Fin m → Fin n → Rat) (b : Fin m → Rat) :
    StrassenConverse.FarkasPrimal A b ↔ ¬ StrassenConverse.FarkasDual A b := by
  rw [farkasPrimal_iff, farkasDual_iff]
  exact StrassenPositivstellensatz.farkas_iff_not_dual _ _

private theorem conicSeparator_iff {m n : Nat} (M : Fin m → Fin n → Rat) (c : Fin n → Rat) :
    StrassenConverse.ConicSeparator M c ↔
      StrassenPositivstellensatz.ConicSeparator (fun k j => toRatQ (M k j)) (fun j => toRatQ (c j)) := by
  constructor
  · rintro ⟨w, hnn, hM, hc⟩
    refine ⟨fun j => toRatQ (w j), ?_, ?_, ?_⟩
    · intro j; rw [← ofRatQ_le_iff, ofRatQ_zero, ofRatQ_toRatQ]; exact hnn j
    · intro k; rw [← ofRatQ_le_iff, ofRatQ_zero, dotRat_toRatQ]; exact hM k
    · rw [← ofRatQ_lt_iff, ofRatQ_zero, dotRat_toRatQ]; exact hc
  · rintro ⟨w, hnn, hM, hc⟩
    refine ⟨fun j => ofRatQ (w j), ?_, ?_, ?_⟩
    · intro j; have h := (ofRatQ_le_iff _ _).mpr (hnn j); rw [ofRatQ_zero] at h; exact h
    · intro k
      have h := (ofRatQ_le_iff _ _).mpr (hM k)
      rw [ofRatQ_zero, ofRatQ_dotFin] at h
      have hMk : (fun j => ofRatQ (toRatQ (M k j))) = M k := by funext j; exact ofRatQ_toRatQ (M k j)
      rw [hMk] at h; exact h
    · have h := (ofRatQ_lt_iff _ _).mpr hc
      rw [ofRatQ_zero, ofRatQ_dotFin] at h
      have hc' : (fun j => ofRatQ (toRatQ (c j))) = c := by funext j; exact ofRatQ_toRatQ (c j)
      rw [hc'] at h; exact h

private theorem conicCertificate_iff {m n : Nat} (M : Fin m → Fin n → Rat) (c : Fin n → Rat) :
    StrassenConverse.ConicCertificate M c ↔
      StrassenPositivstellensatz.ConicCertificate (fun k j => toRatQ (M k j)) (fun j => toRatQ (c j)) := by
  constructor
  · rintro ⟨q, hnn, hcert⟩
    refine ⟨fun k => toRatQ (q k), ?_, ?_⟩
    · intro k; rw [← ofRatQ_le_iff, ofRatQ_zero, ofRatQ_toRatQ]; exact hnn k
    · intro j
      rw [← ofRatQ_le_iff, ofRatQ_zero, ofRatQ_add, ofRatQ_toRatQ, ofRatQ_sumFin]
      have hfn : (fun k => ofRatQ (RatQ.mul (toRatQ (q k)) (toRatQ (M k j)))) = (fun k => q k * M k j) := by
        funext k; rw [ofRatQ_mul, ofRatQ_toRatQ, ofRatQ_toRatQ]
      rw [hfn, Rat.add_comm]; exact hcert j
  · rintro ⟨q, hnn, hcert⟩
    refine ⟨fun k => ofRatQ (q k), ?_, ?_⟩
    · intro k; have h := (ofRatQ_le_iff _ _).mpr (hnn k); rw [ofRatQ_zero] at h; exact h
    · intro j
      have h := (ofRatQ_le_iff _ _).mpr (hcert j)
      rw [ofRatQ_zero, ofRatQ_add, ofRatQ_toRatQ, ofRatQ_sumFin] at h
      have hfn : (fun k => ofRatQ (RatQ.mul (q k) (toRatQ (M k j)))) = (fun k => ofRatQ (q k) * M k j) := by
        funext k; rw [ofRatQ_mul, ofRatQ_toRatQ]
      rw [hfn, Rat.add_comm] at h; exact h

theorem conic_farkas_duality {m n : Nat} (M : Fin m → Fin n → Rat) (c : Fin n → Rat) :
    (StrassenConverse.ConicCertificate M c ↔ ¬ StrassenConverse.ConicSeparator M c) ∧
    (StrassenConverse.ConicCertificate M c ∨ StrassenConverse.ConicSeparator M c) := by
  rw [conicCertificate_iff, conicSeparator_iff]
  have hdich := StrassenPositivstellensatz.conic_farkas_dichotomy (fun k j => toRatQ (M k j)) (fun j => toRatQ (c j))
  refine ⟨⟨fun hcert hsep => StrassenPositivstellensatz.conic_farkas_weak_duality hsep hcert,
    fun hnosep => match hdich with | Or.inl hsep => absurd hsep hnosep | Or.inr hcert => hcert⟩,
    hdich.symm⟩

private theorem natCatalyticCert_iff {m n : Nat} (u v : Fin m → Fin n → Nat) (x y : Fin n → Nat) :
    StrassenConverse.NatCatalyticCert u v x y ↔ StrassenPositivstellensatz.NatCatalyticCert u v x y := by
  unfold StrassenConverse.NatCatalyticCert StrassenPositivstellensatz.NatCatalyticCert
  constructor <;> (rintro ⟨D, hD, q, hq⟩; refine ⟨D, hD, q, fun j => ?_⟩)
  · rw [← sumNat_eq, ← sumNat_eq]; exact hq j
  · rw [sumNat_eq, sumNat_eq]; exact hq j

private theorem natConeSeparator_iff {m n : Nat} (u v : Fin m → Fin n → Nat) (x y : Fin n → Nat) :
    StrassenConverse.NatConeSeparator u v x y ↔ StrassenPositivstellensatz.NatConeSeparator u v x y := by
  constructor
  · rintro ⟨w, hnn, hmove, hsep⟩
    refine ⟨fun j => toRatQ (w j), ?_, ?_, ?_⟩
    · intro j; rw [← ofRatQ_le_iff, ofRatQ_zero, ofRatQ_toRatQ]; exact hnn j
    · intro k
      rw [← ofRatQ_le_iff, ofRatQ_dotNatRat, ofRatQ_dotNatRat]
      have hw : (fun j => ofRatQ (toRatQ (w j))) = w := by funext j; exact ofRatQ_toRatQ (w j)
      rw [hw]; exact hmove k
    · rw [← ofRatQ_lt_iff, ofRatQ_dotNatRat, ofRatQ_dotNatRat]
      have hw : (fun j => ofRatQ (toRatQ (w j))) = w := by funext j; exact ofRatQ_toRatQ (w j)
      rw [hw]; exact hsep
  · rintro ⟨w, hnn, hmove, hsep⟩
    refine ⟨fun j => ofRatQ (w j), ?_, ?_, ?_⟩
    · intro j; have h := (ofRatQ_le_iff _ _).mpr (hnn j); rw [ofRatQ_zero] at h; exact h
    · intro k
      have h := (ofRatQ_le_iff _ _).mpr (hmove k)
      rw [ofRatQ_dotNatRat, ofRatQ_dotNatRat] at h; exact h
    · have h := (ofRatQ_lt_iff _ _).mpr hsep
      rw [ofRatQ_dotNatRat, ofRatQ_dotNatRat] at h; exact h

theorem nat_cone_farkas_duality {m n : Nat} (u v : Fin m → Fin n → Nat) (x y : Fin n → Nat) :
    (StrassenConverse.NatCatalyticCert u v x y ↔ ¬ StrassenConverse.NatConeSeparator u v x y) ∧
    (StrassenConverse.NatCatalyticCert u v x y ∨ StrassenConverse.NatConeSeparator u v x y) := by
  rw [natCatalyticCert_iff, natConeSeparator_iff]
  have hdich := StrassenPositivstellensatz.nat_cone_farkas_dichotomy u v x y
  refine ⟨⟨fun hcert hsep => StrassenPositivstellensatz.nat_cone_weak_duality hsep hcert,
    fun hnosep => match hdich with | Or.inl hsep => absurd hsep hnosep | Or.inr hcert => hcert⟩,
    hdich.symm⟩

/-! ## Section 4: `Z2Semiring`, `TensorProfile`, and Finite-Power Catalytic Cones -/

def toZ2Point (φ : StrassenConverse.RatSpectralPoint StrassenConverse.Z2Semiring.ops) :
    StrassenPositivstellensatz.RatSpectralPoint StrassenPositivstellensatz.Z2Semiring.semiring where
  eval x := toRatQ (φ.eval (ofZ2 x))
  nonneg x := RatQ.le_of_eqv_left toRatQ_zero ((toRatQ_le_iff _ _).mpr (φ.nonneg (ofZ2 x)))
  map_zero := by change RatQ.eqv (toRatQ (φ.eval StrassenConverse.Z2Semiring.ops.zero)) RatQ.zero; rw [φ.map_zero]; exact toRatQ_zero
  map_one := by change RatQ.eqv (toRatQ (φ.eval StrassenConverse.Z2Semiring.ops.one)) RatQ.one; rw [φ.map_one]; exact toRatQ_one
  map_add a b := by
    change RatQ.eqv (toRatQ (φ.eval (StrassenConverse.Z2Semiring.ops.add (ofZ2 a) (ofZ2 b)))) _
    rw [φ.map_add]; exact toRatQ_add _ _
  map_mul a b := by
    change RatQ.eqv (toRatQ (φ.eval (StrassenConverse.Z2Semiring.ops.mul (ofZ2 a) (ofZ2 b)))) _
    rw [φ.map_mul]; exact toRatQ_mul _ _
  monotone h := (toRatQ_le_iff _ _).mpr (φ.monotone h)

def ofZ2Point (φ : StrassenPositivstellensatz.RatSpectralPoint StrassenPositivstellensatz.Z2Semiring.semiring) :
    StrassenConverse.RatSpectralPoint StrassenConverse.Z2Semiring.ops where
  eval x := ofRatQ (φ.eval (toZ2 x))
  nonneg x := by rw [← ofRatQ_zero, ofRatQ_le_iff]; exact φ.nonneg (toZ2 x)
  map_zero := by rw [← ofRatQ_zero, ofRatQ_eq_iff]; exact φ.map_zero
  map_one := by rw [← ofRatQ_one, ofRatQ_eq_iff]; exact φ.map_one
  map_add a b := by rw [← ofRatQ_add, ofRatQ_eq_iff]; exact φ.map_add (toZ2 a) (toZ2 b)
  map_mul a b := by rw [← ofRatQ_mul, ofRatQ_eq_iff]; exact φ.map_mul (toZ2 a) (toZ2 b)
  monotone h := (ofRatQ_le_iff _ _).mpr (φ.monotone h)

theorem z2_spectral_classification :
    (∃ φ : StrassenConverse.RatSpectralPoint StrassenConverse.Z2Semiring.ops,
      ∀ x : StrassenConverse.Z2Semiring, φ.eval x = ((x.even + x.odd : Nat) : Rat)) ∧
    (∀ (φ : StrassenConverse.RatSpectralPoint StrassenConverse.Z2Semiring.ops) (x : StrassenConverse.Z2Semiring),
      φ.eval x = ((x.even + x.odd : Nat) : Rat)) := by
  constructor
  · refine ⟨ofZ2Point StrassenPositivstellensatz.Z2Semiring.augSpectralPoint, fun x => ?_⟩
    exact ofRatQ_ofNat (x.even + x.odd)
  · intro φ x
    have h := StrassenPositivstellensatz.Z2Semiring.spectral_classification (toZ2Point φ) (toZ2 x)
    have h' : ofRatQ (toRatQ (φ.eval x)) = ofRatQ (RatQ.ofNat (x.even + x.odd)) :=
      (ofRatQ_eq_iff _ _).mpr h
    rw [ofRatQ_toRatQ, ofRatQ_ofNat] at h'
    exact h'

private theorem z2_forall_spec_iff (x y : StrassenConverse.Z2Semiring) :
    (∀ φ : StrassenConverse.RatSpectralPoint StrassenConverse.Z2Semiring.ops, φ.eval x ≤ φ.eval y) ↔
    (∀ φ : StrassenPositivstellensatz.RatSpectralPoint StrassenPositivstellensatz.Z2Semiring.semiring,
      RatQ.le (φ.eval (toZ2 x)) (φ.eval (toZ2 y))) := by
  constructor
  · intro h φ; exact (ofRatQ_le_iff _ _).mp (h (ofZ2Point φ))
  · intro h φ; exact (toRatQ_le_iff _ _).mp (h (toZ2Point φ))

theorem z2_catalytic_positivstellensatz_converse (x y : StrassenConverse.Z2Semiring) :
    ((∀ φ : StrassenConverse.RatSpectralPoint StrassenConverse.Z2Semiring.ops, φ.eval x ≤ φ.eval y) ↔
      StrassenConverse.Z2Semiring.ops.le
        (StrassenConverse.Z2Semiring.ops.mul x StrassenConverse.Z2Semiring.catalyst)
        (StrassenConverse.Z2Semiring.ops.mul y StrassenConverse.Z2Semiring.catalyst)) ∧
    ((∀ φ : StrassenConverse.RatSpectralPoint StrassenConverse.Z2Semiring.ops, φ.eval x ≤ φ.eval y) ↔
      ∀ n : Nat, StrassenConverse.Z2Semiring.ops.le
        (StrassenConverse.Z2Semiring.ops.mul (StrassenConverse.Z2Semiring.ops.pow x n) StrassenConverse.Z2Semiring.catalyst)
        (StrassenConverse.Z2Semiring.ops.mul (StrassenConverse.Z2Semiring.ops.pow y n) StrassenConverse.Z2Semiring.catalyst)) := by
  rw [z2_forall_spec_iff]
  constructor
  · exact StrassenPositivstellensatz.Z2Semiring.one_step_catalytic_converse (toZ2 x) (toZ2 y)
  · have h := StrassenPositivstellensatz.Z2Semiring.catalytic_positivstellensatz_converse (toZ2 x) (toZ2 y)
    refine h.trans ⟨fun hall n => ?_, fun hall n => ?_⟩
    · have hn := hall n
      rw [← toZ2_pow x n, ← toZ2_pow y n] at hn
      exact hn
    · have hn := hall n
      rw [← toZ2_pow x n, ← toZ2_pow y n]
      exact hn

def toTPPoint (φ : StrassenConverse.RatSpectralPoint StrassenConverse.TensorProfile.ops) :
    StrassenPositivstellensatz.RatSpectralPoint StrassenPositivstellensatz.TensorProfile.semiring where
  eval x := toRatQ (φ.eval (ofTP x))
  nonneg x := RatQ.le_of_eqv_left toRatQ_zero ((toRatQ_le_iff _ _).mpr (φ.nonneg (ofTP x)))
  map_zero := by change RatQ.eqv (toRatQ (φ.eval StrassenConverse.TensorProfile.ops.zero)) RatQ.zero; rw [φ.map_zero]; exact toRatQ_zero
  map_one := by change RatQ.eqv (toRatQ (φ.eval StrassenConverse.TensorProfile.ops.one)) RatQ.one; rw [φ.map_one]; exact toRatQ_one
  map_add a b := by
    change RatQ.eqv (toRatQ (φ.eval (StrassenConverse.TensorProfile.ops.add (ofTP a) (ofTP b)))) _
    rw [φ.map_add]; exact toRatQ_add _ _
  map_mul a b := by
    change RatQ.eqv (toRatQ (φ.eval (StrassenConverse.TensorProfile.ops.mul (ofTP a) (ofTP b)))) _
    rw [φ.map_mul]; exact toRatQ_mul _ _
  monotone h := (toRatQ_le_iff _ _).mpr (φ.monotone h)

def ofTPPoint (φ : StrassenPositivstellensatz.RatSpectralPoint StrassenPositivstellensatz.TensorProfile.semiring) :
    StrassenConverse.RatSpectralPoint StrassenConverse.TensorProfile.ops where
  eval x := ofRatQ (φ.eval (toTP x))
  nonneg x := by rw [← ofRatQ_zero, ofRatQ_le_iff]; exact φ.nonneg (toTP x)
  map_zero := by rw [← ofRatQ_zero, ofRatQ_eq_iff]; exact φ.map_zero
  map_one := by rw [← ofRatQ_one, ofRatQ_eq_iff]; exact φ.map_one
  map_add a b := by rw [← ofRatQ_add, ofRatQ_eq_iff]; exact φ.map_add (toTP a) (toTP b)
  map_mul a b := by rw [← ofRatQ_mul, ofRatQ_eq_iff]; exact φ.map_mul (toTP a) (toTP b)
  monotone h := (ofRatQ_le_iff _ _).mpr (φ.monotone h)

theorem tensor_spectral_classification :
    (∀ j : Fin 4, ∃ φ : StrassenConverse.RatSpectralPoint StrassenConverse.TensorProfile.ops,
      ∀ x : StrassenConverse.TensorProfile, φ.eval x = ((x.coord j : Nat) : Rat)) ∧
    (∀ φ : StrassenConverse.RatSpectralPoint StrassenConverse.TensorProfile.ops,
      ∃ j : Fin 4, ∀ x : StrassenConverse.TensorProfile, φ.eval x = ((x.coord j : Nat) : Rat)) := by
  constructor
  · intro j
    refine ⟨ofTPPoint (StrassenPositivstellensatz.TensorProfile.coordPoint j), fun x => ?_⟩
    show ofRatQ (RatQ.ofNat ((toTP x).coordVec j)) = ((x.coord j : Nat) : Rat)
    rw [toTP_coord x j, ofRatQ_ofNat]
  · intro φ
    obtain ⟨j, hj⟩ := StrassenPositivstellensatz.TensorProfile.spectral_classification (toTPPoint φ)
    refine ⟨j, fun x => ?_⟩
    have hx : ofRatQ (toRatQ (φ.eval x)) = ofRatQ (RatQ.ofNat ((toTP x).coordVec j)) :=
      (ofRatQ_eq_iff _ _).mpr (hj (toTP x))
    rw [ofRatQ_toRatQ, ofRatQ_ofNat, ← toTP_coord x j] at hx
    exact hx

private theorem tp_forall_spec_iff (x y : StrassenConverse.TensorProfile) :
    (∀ φ : StrassenConverse.RatSpectralPoint StrassenConverse.TensorProfile.ops, φ.eval x ≤ φ.eval y) ↔
    (∀ φ : StrassenPositivstellensatz.RatSpectralPoint StrassenPositivstellensatz.TensorProfile.semiring,
      RatQ.le (φ.eval (toTP x)) (φ.eval (toTP y))) := by
  constructor
  · intro h φ; exact (ofRatQ_le_iff _ _).mp (h (ofTPPoint φ))
  · intro h φ; exact (toRatQ_le_iff _ _).mp (h (toTPPoint φ))

theorem tensor_positivstellensatz_converse (x y : StrassenConverse.TensorProfile) :
    ((∀ φ : StrassenConverse.RatSpectralPoint StrassenConverse.TensorProfile.ops, φ.eval x ≤ φ.eval y) ↔
      StrassenConverse.TensorProfile.ops.le x y) ∧
    ((∀ φ : StrassenConverse.RatSpectralPoint StrassenConverse.TensorProfile.ops, φ.eval x ≤ φ.eval y) ↔
      ∃ z w : StrassenConverse.TensorProfile,
        (∀ φ : StrassenConverse.RatSpectralPoint StrassenConverse.TensorProfile.ops, 0 < φ.eval z) ∧
        ∀ n : Nat, 1 ≤ n → StrassenConverse.TensorProfile.ops.le
          (StrassenConverse.TensorProfile.ops.mul (StrassenConverse.TensorProfile.ops.pow x n) z)
          (StrassenConverse.TensorProfile.ops.mul (StrassenConverse.TensorProfile.ops.pow y n) w)) := by
  rw [tp_forall_spec_iff]
  constructor
  · exact StrassenPositivstellensatz.TensorProfile.positivstellensatz_converse_le (toTP x) (toTP y)
  · have h := StrassenPositivstellensatz.TensorProfile.positivstellensatz_converse_amortized (toTP x) (toTP y)
    refine h.trans ⟨?_, ?_⟩
    · rintro ⟨z, w, hz, hall⟩
      refine ⟨ofTP z, ofTP w, ?_, ?_⟩
      · intro φ
        have hpos := hz (toTPPoint φ)
        exact (toRatQ_lt_iff _ _).mp (RatQ.lt_of_eqv_left (RatQ.eqv_symm toRatQ_zero) hpos)
      · intro n hn
        have hle := hall n hn
        rw [StrassenPositivstellensatz.TensorProfile.semiring_pow_eq,
            StrassenPositivstellensatz.TensorProfile.semiring_pow_eq,
            ← toTP_pow x n, ← toTP_pow y n] at hle
        exact hle
    · rintro ⟨z, w, hz, hall⟩
      refine ⟨toTP z, toTP w, ?_, ?_⟩
      · intro φ
        have hpos : ofRatQ RatQ.zero < ofRatQ (φ.eval (toTP z)) := by
          rw [ofRatQ_zero]; exact hz (ofTPPoint φ)
        exact (ofRatQ_lt_iff _ _).mp hpos
      · intro n hn
        have hle := hall n hn
        rw [StrassenPositivstellensatz.TensorProfile.semiring_pow_eq,
            StrassenPositivstellensatz.TensorProfile.semiring_pow_eq,
            ← toTP_pow x n, ← toTP_pow y n]
        exact hle

private theorem ofRatQ_weightedSpectral (w : Fin 4 → RatQ) (x : StrassenConverse.TensorProfile) :
    ofRatQ (StrassenPositivstellensatz.TensorProfile.weightedSpectral w (toTP x)) =
      StrassenConverse.TensorProfile.weightedSpectral (fun j => ofRatQ (w j)) x := by
  unfold StrassenPositivstellensatz.TensorProfile.weightedSpectral StrassenConverse.TensorProfile.weightedSpectral
  rw [ofRatQ_sumFin]
  have hfn : (fun j : Fin 4 => ofRatQ (RatQ.mul (w j) ((StrassenPositivstellensatz.TensorProfile.coordPoint j).eval (toTP x)))) =
      (fun j : Fin 4 => ofRatQ (w j) * ((x.coord j : Nat) : Rat)) := by
    funext j
    show ofRatQ (RatQ.mul (w j) (RatQ.ofNat ((toTP x).coordVec j))) = ofRatQ (w j) * ((x.coord j : Nat) : Rat)
    rw [ofRatQ_mul, ofRatQ_ofNat, ← toTP_coord x j]
  rw [hfn]

private theorem weightedSpectral_toRatQ (w : Fin 4 → Rat) (x : StrassenConverse.TensorProfile) :
    ofRatQ (StrassenPositivstellensatz.TensorProfile.weightedSpectral (fun j => toRatQ (w j)) (toTP x)) =
      StrassenConverse.TensorProfile.weightedSpectral w x := by
  rw [ofRatQ_weightedSpectral]
  have hw : (fun j => ofRatQ (toRatQ (w j))) = w := by funext j; exact ofRatQ_toRatQ (w j)
  rw [hw]

private theorem catalyticConeDom_iff {m : Nat} (u v : Fin m → StrassenConverse.TensorProfile)
    (x y : StrassenConverse.TensorProfile) :
    StrassenConverse.TensorProfile.CatalyticConeDom u v x y ↔
      StrassenPositivstellensatz.TensorProfile.CatalyticConeDom (fun k => toTP (u k)) (fun k => toTP (v k)) (toTP x) (toTP y) := by
  unfold StrassenConverse.TensorProfile.CatalyticConeDom StrassenPositivstellensatz.TensorProfile.CatalyticConeDom
  constructor <;> (rintro ⟨D, hD, q, hle⟩; refine ⟨D, hD, q, ?_⟩)
  · change StrassenPositivstellensatz.TensorProfile.le
      (toTP (StrassenConverse.TensorProfile.ops.add (StrassenConverse.TensorProfile.ops.smul D x)
        (StrassenConverse.TensorProfile.sumProfile (fun k => StrassenConverse.TensorProfile.ops.smul (q k) (v k)))))
      (toTP (StrassenConverse.TensorProfile.ops.add (StrassenConverse.TensorProfile.ops.smul D y)
        (StrassenConverse.TensorProfile.sumProfile (fun k => StrassenConverse.TensorProfile.ops.smul (q k) (u k))))) at hle
    have hL : toTP (StrassenConverse.TensorProfile.ops.add (StrassenConverse.TensorProfile.ops.smul D x)
        (StrassenConverse.TensorProfile.sumProfile (fun k => StrassenConverse.TensorProfile.ops.smul (q k) (v k)))) =
        StrassenPositivstellensatz.TensorProfile.add (StrassenPositivstellensatz.TensorProfile.smul D (toTP x))
          (StrassenPositivstellensatz.TensorProfile.sumProfile m (fun k => StrassenPositivstellensatz.TensorProfile.smul (q k) (toTP (v k)))) := by
      show StrassenPositivstellensatz.TensorProfile.add (toTP (StrassenConverse.TensorProfile.ops.smul D x))
        (toTP (StrassenConverse.TensorProfile.sumProfile (fun k => StrassenConverse.TensorProfile.ops.smul (q k) (v k)))) = _
      rw [toTP_smul, toTP_sumProfile]
      have hf : (fun k => toTP (StrassenConverse.TensorProfile.ops.smul (q k) (v k))) =
          (fun k => StrassenPositivstellensatz.TensorProfile.smul (q k) (toTP (v k))) := by
        funext k; exact toTP_smul (q k) (v k)
      rw [hf]
    have hR : toTP (StrassenConverse.TensorProfile.ops.add (StrassenConverse.TensorProfile.ops.smul D y)
        (StrassenConverse.TensorProfile.sumProfile (fun k => StrassenConverse.TensorProfile.ops.smul (q k) (u k)))) =
        StrassenPositivstellensatz.TensorProfile.add (StrassenPositivstellensatz.TensorProfile.smul D (toTP y))
          (StrassenPositivstellensatz.TensorProfile.sumProfile m (fun k => StrassenPositivstellensatz.TensorProfile.smul (q k) (toTP (u k)))) := by
      show StrassenPositivstellensatz.TensorProfile.add (toTP (StrassenConverse.TensorProfile.ops.smul D y))
        (toTP (StrassenConverse.TensorProfile.sumProfile (fun k => StrassenConverse.TensorProfile.ops.smul (q k) (u k)))) = _
      rw [toTP_smul, toTP_sumProfile]
      have hf : (fun k => toTP (StrassenConverse.TensorProfile.ops.smul (q k) (u k))) =
          (fun k => StrassenPositivstellensatz.TensorProfile.smul (q k) (toTP (u k))) := by
        funext k; exact toTP_smul (q k) (u k)
      rw [hf]
    rw [hL, hR] at hle
    exact hle
  · have hL : toTP (StrassenConverse.TensorProfile.ops.add (StrassenConverse.TensorProfile.ops.smul D x)
        (StrassenConverse.TensorProfile.sumProfile (fun k => StrassenConverse.TensorProfile.ops.smul (q k) (v k)))) =
        StrassenPositivstellensatz.TensorProfile.add (StrassenPositivstellensatz.TensorProfile.smul D (toTP x))
          (StrassenPositivstellensatz.TensorProfile.sumProfile m (fun k => StrassenPositivstellensatz.TensorProfile.smul (q k) (toTP (v k)))) := by
      show StrassenPositivstellensatz.TensorProfile.add (toTP (StrassenConverse.TensorProfile.ops.smul D x))
        (toTP (StrassenConverse.TensorProfile.sumProfile (fun k => StrassenConverse.TensorProfile.ops.smul (q k) (v k)))) = _
      rw [toTP_smul, toTP_sumProfile]
      have hf : (fun k => toTP (StrassenConverse.TensorProfile.ops.smul (q k) (v k))) =
          (fun k => StrassenPositivstellensatz.TensorProfile.smul (q k) (toTP (v k))) := by
        funext k; exact toTP_smul (q k) (v k)
      rw [hf]
    have hR : toTP (StrassenConverse.TensorProfile.ops.add (StrassenConverse.TensorProfile.ops.smul D y)
        (StrassenConverse.TensorProfile.sumProfile (fun k => StrassenConverse.TensorProfile.ops.smul (q k) (u k)))) =
        StrassenPositivstellensatz.TensorProfile.add (StrassenPositivstellensatz.TensorProfile.smul D (toTP y))
          (StrassenPositivstellensatz.TensorProfile.sumProfile m (fun k => StrassenPositivstellensatz.TensorProfile.smul (q k) (toTP (u k)))) := by
      show StrassenPositivstellensatz.TensorProfile.add (toTP (StrassenConverse.TensorProfile.ops.smul D y))
        (toTP (StrassenConverse.TensorProfile.sumProfile (fun k => StrassenConverse.TensorProfile.ops.smul (q k) (u k)))) = _
      rw [toTP_smul, toTP_sumProfile]
      have hf : (fun k => toTP (StrassenConverse.TensorProfile.ops.smul (q k) (u k))) =
          (fun k => StrassenPositivstellensatz.TensorProfile.smul (q k) (toTP (u k))) := by
        funext k; exact toTP_smul (q k) (u k)
      rw [hf]
    change StrassenPositivstellensatz.TensorProfile.le
      (toTP (StrassenConverse.TensorProfile.ops.add (StrassenConverse.TensorProfile.ops.smul D x)
        (StrassenConverse.TensorProfile.sumProfile (fun k => StrassenConverse.TensorProfile.ops.smul (q k) (v k)))))
      (toTP (StrassenConverse.TensorProfile.ops.add (StrassenConverse.TensorProfile.ops.smul D y)
        (StrassenConverse.TensorProfile.sumProfile (fun k => StrassenConverse.TensorProfile.ops.smul (q k) (u k)))))
    rw [hL, hR]
    exact hle

private theorem spectralConeSeparator_iff {m : Nat} (u v : Fin m → StrassenConverse.TensorProfile)
    (x y : StrassenConverse.TensorProfile) :
    StrassenConverse.TensorProfile.SpectralConeSeparator u v x y ↔
      StrassenPositivstellensatz.TensorProfile.SpectralConeSeparator (fun k => toTP (u k)) (fun k => toTP (v k)) (toTP x) (toTP y) := by
  constructor
  · rintro ⟨w, hnn, hmove, hsep⟩
    refine ⟨fun j => toRatQ (w j), ?_, ?_, ?_⟩
    · intro j; rw [← ofRatQ_le_iff, ofRatQ_zero, ofRatQ_toRatQ]; exact hnn j
    · intro k; rw [← ofRatQ_le_iff, weightedSpectral_toRatQ, weightedSpectral_toRatQ]; exact hmove k
    · rw [← ofRatQ_lt_iff, weightedSpectral_toRatQ, weightedSpectral_toRatQ]; exact hsep
  · rintro ⟨w, hnn, hmove, hsep⟩
    refine ⟨fun j => ofRatQ (w j), ?_, ?_, ?_⟩
    · intro j; have h := (ofRatQ_le_iff _ _).mpr (hnn j); rw [ofRatQ_zero] at h; exact h
    · intro k
      have h := (ofRatQ_le_iff _ _).mpr (hmove k)
      rw [ofRatQ_weightedSpectral, ofRatQ_weightedSpectral] at h; exact h
    · have h := (ofRatQ_lt_iff _ _).mpr hsep
      rw [ofRatQ_weightedSpectral, ofRatQ_weightedSpectral] at h; exact h

private theorem cone_forall_w_iff {m : Nat} (u v : Fin m → StrassenConverse.TensorProfile)
    (x y : StrassenConverse.TensorProfile) :
    (∀ w : Fin 4 → Rat, (∀ j, 0 ≤ w j) →
      (∀ k : Fin m, StrassenConverse.TensorProfile.weightedSpectral w (u k) ≤ StrassenConverse.TensorProfile.weightedSpectral w (v k)) →
      StrassenConverse.TensorProfile.weightedSpectral w x ≤ StrassenConverse.TensorProfile.weightedSpectral w y) ↔
    (∀ w : Fin 4 → RatQ, (∀ j, RatQ.le RatQ.zero (w j)) →
      (∀ k : Fin m, RatQ.le (StrassenPositivstellensatz.TensorProfile.weightedSpectral w (toTP (u k)))
                            (StrassenPositivstellensatz.TensorProfile.weightedSpectral w (toTP (v k)))) →
      RatQ.le (StrassenPositivstellensatz.TensorProfile.weightedSpectral w (toTP x))
              (StrassenPositivstellensatz.TensorProfile.weightedSpectral w (toTP y))) := by
  constructor
  · intro h w hnn hmove
    rw [← ofRatQ_le_iff, ofRatQ_weightedSpectral, ofRatQ_weightedSpectral]
    apply h (fun j => ofRatQ (w j))
    · intro j; rw [← ofRatQ_zero, ofRatQ_le_iff]; exact hnn j
    · intro k; rw [← ofRatQ_weightedSpectral, ← ofRatQ_weightedSpectral, ofRatQ_le_iff]; exact hmove k
  · intro h w hnn hmove
    rw [← weightedSpectral_toRatQ w x, ← weightedSpectral_toRatQ w y, ofRatQ_le_iff]
    apply h (fun j => toRatQ (w j))
    · intro j; rw [← ofRatQ_le_iff, ofRatQ_zero, ofRatQ_toRatQ]; exact hnn j
    · intro k; rw [← ofRatQ_le_iff, weightedSpectral_toRatQ, weightedSpectral_toRatQ]; exact hmove k

theorem catalytic_cone_positivstellensatz {m : Nat}
    (u v : Fin m → StrassenConverse.TensorProfile) (x y : StrassenConverse.TensorProfile) :
    ((∀ w : Fin 4 → Rat, (∀ j, 0 ≤ w j) →
      (∀ k : Fin m, StrassenConverse.TensorProfile.weightedSpectral w (u k) ≤
        StrassenConverse.TensorProfile.weightedSpectral w (v k)) →
      StrassenConverse.TensorProfile.weightedSpectral w x ≤
        StrassenConverse.TensorProfile.weightedSpectral w y) ↔
      StrassenConverse.TensorProfile.CatalyticConeDom u v x y) ∧
    (StrassenConverse.TensorProfile.SpectralConeSeparator u v x y ∨
      StrassenConverse.TensorProfile.CatalyticConeDom u v x y) ∧
    ¬ (StrassenConverse.TensorProfile.SpectralConeSeparator u v x y ∧
      StrassenConverse.TensorProfile.CatalyticConeDom u v x y) := by
  rw [cone_forall_w_iff, catalyticConeDom_iff, spectralConeSeparator_iff]
  exact ⟨StrassenPositivstellensatz.TensorProfile.catalytic_cone_positivstellensatz _ _ _ _,
    StrassenPositivstellensatz.TensorProfile.catalytic_cone_dichotomy _ _ _ _,
    fun ⟨hsep, hdom⟩ => StrassenPositivstellensatz.TensorProfile.catalytic_cone_weak_duality hsep hdom⟩

theorem finite_power_catalytic_positivstellensatz {m : Nat} (r : Nat)
    (u v : Fin m → StrassenConverse.TensorProfile) (x y : StrassenConverse.TensorProfile) :
    (∀ w : Fin 4 → Rat, (∀ j, 0 ≤ w j) →
      (∀ k : Fin m, StrassenConverse.TensorProfile.weightedSpectral w (StrassenConverse.TensorProfile.ops.pow (u k) r) ≤
        StrassenConverse.TensorProfile.weightedSpectral w (StrassenConverse.TensorProfile.ops.pow (v k) r)) →
      StrassenConverse.TensorProfile.weightedSpectral w (StrassenConverse.TensorProfile.ops.pow x r) ≤
      StrassenConverse.TensorProfile.weightedSpectral w (StrassenConverse.TensorProfile.ops.pow y r)) ↔
    StrassenConverse.TensorProfile.CatalyticConeDom
      (fun k => StrassenConverse.TensorProfile.ops.pow (u k) r)
      (fun k => StrassenConverse.TensorProfile.ops.pow (v k) r)
      (StrassenConverse.TensorProfile.ops.pow x r)
      (StrassenConverse.TensorProfile.ops.pow y r) := by
  rw [cone_forall_w_iff, catalyticConeDom_iff]
  simp only [toTP_pow]
  exact StrassenPositivstellensatz.TensorProfile.finite_power_catalytic_positivstellensatz r
    (fun k => toTP (u k)) (fun k => toTP (v k)) (toTP x) (toTP y)

/-! ## Section 5: `mm222` Rank Certificates, Boolean Kronecker Additivity, Pareto Boundary & Obstructions -/

private theorem mm222Coeff_eq (i j k : Fin 4) :
    StrassenConverse.mm222Coeff i j k = StrassenPositivstellensatz.mm222Coeff i j k := by
  revert i j k; decide

private theorem mm222Eval_eq (a b : Fin 4 → Int) (k : Fin 4) :
    StrassenConverse.mm222Eval a b k = StrassenPositivstellensatz.mm222Eval a b k := by
  match k with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl

def toCert {R : Nat} (c : StrassenConverse.MatMul22RankCert R) :
    StrassenPositivstellensatz.MatMul22RankCert R where
  U := c.U
  V := c.V
  W := c.W
  tensor_ok i j k := by
    rw [← sumInt_eq, ← mm222Coeff_eq]
    exact c.exact i j k

def ofCert {R : Nat} (c : StrassenPositivstellensatz.MatMul22RankCert R) :
    StrassenConverse.MatMul22RankCert R where
  U := c.U
  V := c.V
  W := c.W
  exact i j k := by
    rw [sumInt_eq, mm222Coeff_eq]
    exact c.tensor_ok i j k

theorem mm222_rank_certificates_and_powers :
    (∀ {R : Nat} (c : StrassenConverse.MatMul22RankCert R) (a b : Fin 4 → Int) (k : Fin 4),
      c.eval a b k = StrassenConverse.mm222Eval a b k) ∧
    Nonempty (StrassenConverse.MatMul22RankCert 7) ∧
    Nonempty (StrassenConverse.MatMul22RankCert 8) ∧
    (∀ φ : StrassenConverse.RatSpectralPoint StrassenConverse.TensorProfile.ops,
      φ.eval StrassenConverse.mm222Profile ≤ (7 : Rat)) ∧
    (∀ k : Nat, 1 ≤ k →
      (StrassenConverse.TensorProfile.ops.pow StrassenConverse.mm222Profile k).rankBound <
      (StrassenConverse.TensorProfile.ops.pow StrassenConverse.mm222NaiveProfile k).rankBound) ∧
    ((StrassenConverse.TensorProfile.ops.pow StrassenConverse.mm222Profile 3).rankBound = 343 ∧
     (StrassenConverse.TensorProfile.ops.pow StrassenConverse.mm222NaiveProfile 3).rankBound = 512 ∧
     (StrassenConverse.TensorProfile.ops.pow StrassenConverse.mm222Profile 4).rankBound = 2401 ∧
     (StrassenConverse.TensorProfile.ops.pow StrassenConverse.mm222NaiveProfile 4).rankBound = 4096 ∧
     (StrassenConverse.TensorProfile.ops.pow StrassenConverse.mm222Profile 5).rankBound = 16807 ∧
     (StrassenConverse.TensorProfile.ops.pow StrassenConverse.mm222NaiveProfile 5).rankBound = 32768) := by
  refine ⟨?_, ⟨ofCert StrassenPositivstellensatz.strassenCert⟩,
    ⟨ofCert StrassenPositivstellensatz.naiveCert⟩, ?_, ?_,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  · intro R c a b k
    have hev : c.eval a b k = (toCert c).eval a b k := by
      unfold StrassenConverse.MatMul22RankCert.eval StrassenPositivstellensatz.MatMul22RankCert.eval
      simp only [sumInt_eq]
      rfl
    rw [hev, mm222Eval_eq]
    exact (toCert c).eval_eq_mm222 a b k
  · intro φ
    have h := StrassenPositivstellensatz.mm222_spectral_le_seven (toTPPoint φ)
    have h' : ofRatQ (toRatQ (φ.eval StrassenConverse.mm222Profile)) ≤ ofRatQ (RatQ.ofNat 7) :=
      (ofRatQ_le_iff _ _).mpr h
    rw [ofRatQ_toRatQ, ofRatQ_ofNat] at h'
    exact h'
  · intro k hk
    have h1 := congrArg StrassenPositivstellensatz.TensorProfile.rankBound
      (toTP_pow StrassenConverse.mm222Profile k)
    have h2 := congrArg StrassenPositivstellensatz.TensorProfile.rankBound
      (toTP_pow StrassenConverse.mm222NaiveProfile k)
    change (StrassenConverse.TensorProfile.ops.pow StrassenConverse.mm222Profile k).rankBound = _ at h1
    change (StrassenConverse.TensorProfile.ops.pow StrassenConverse.mm222NaiveProfile k).rankBound = _ at h2
    rw [h1, h2]
    exact StrassenPositivstellensatz.mm222_pow_rank_lt_naive k hk

private theorem nat_beq_eq_natEqb (a b : Nat) :
    (a == b) = StrassenPositivstellensatz.natEqb a b := by
  unfold StrassenPositivstellensatz.natEqb
  by_cases h : a = b
  · subst h; simp
  · simp [h]

private theorem idBoolMat_eq (N : Nat) :
    StrassenConverse.idBoolMat N = StrassenPositivstellensatz.idBoolMat N := by
  funext i j; exact nat_beq_eq_natEqb i.val j.val

private theorem derange3_eq :
    StrassenConverse.derange3 = StrassenPositivstellensatz.derange3 := by
  funext i j
  unfold StrassenConverse.derange3 StrassenPositivstellensatz.derange3
  rw [nat_beq_eq_natEqb]

private theorem fstIdx_eq {a b : Nat} (i : Fin (a * b)) :
    StrassenConverse.fstIdx i = StrassenPositivstellensatz.fstIdx i :=
  Fin.ext rfl

private theorem sndIdx_eq {a b : Nat} (i : Fin (a * b)) :
    StrassenConverse.sndIdx i = StrassenPositivstellensatz.sndIdx i :=
  Fin.ext rfl

private theorem kronBool_eq {m1 n1 m2 n2 : Nat}
    (A : StrassenConverse.BoolMat m1 n1) (B : StrassenConverse.BoolMat m2 n2) :
    StrassenConverse.kronBool A B = StrassenPositivstellensatz.kronBool A B := by
  funext i j
  unfold StrassenConverse.kronBool StrassenPositivstellensatz.kronBool
  rw [fstIdx_eq, fstIdx_eq, sndIdx_eq, sndIdx_eq]

private theorem b2n_eq (b : Bool) : (if b then 1 else 0) = StrassenPositivstellensatz.b2n b := by
  cases b <;> rfl

private theorem matWeight_eq {m n : Nat} (M : StrassenConverse.BoolMat m n) :
    StrassenConverse.matWeight M = StrassenPositivstellensatz.matWeight M := by
  unfold StrassenConverse.matWeight StrassenPositivstellensatz.matWeight
  rw [sumNat_eq]
  congr 1; funext i
  rw [sumNat_eq]
  congr 1; funext j
  exact b2n_eq (M i j)

private theorem isRectPartition_iff {m n : Nat} (M : StrassenConverse.BoolMat m n)
    (k : Nat) (rs : Fin k → StrassenConverse.BoolRect m n) :
    StrassenConverse.IsRectPartition M k rs ↔ StrassenPositivstellensatz.IsRectPartition M k rs := by
  unfold StrassenConverse.IsRectPartition StrassenPositivstellensatz.IsRectPartition
  constructor <;> (intro h i j; have hij := h i j)
  · rw [← sumNat_eq, ← b2n_eq]; simpa only [b2n_eq] using hij
  · rw [sumNat_eq, b2n_eq]; simpa only [b2n_eq] using hij

private theorem hasSumRankLe_iff {m n : Nat} (M : StrassenConverse.BoolMat m n) (k : Nat) :
    StrassenConverse.HasSumRankLe M k ↔ StrassenPositivstellensatz.HasSumRankLe M k := by
  unfold StrassenConverse.HasSumRankLe StrassenPositivstellensatz.HasSumRankLe
  constructor
  · rintro ⟨rs, hrs⟩; exact ⟨rs, (isRectPartition_iff M k rs).mp hrs⟩
  · rintro ⟨rs, hrs⟩; exact ⟨rs, (isRectPartition_iff M k rs).mpr hrs⟩

theorem boolean_kron_id_rank_additive_and_derange3 :
    (∀ {m n : Nat} (N : Nat) (B : StrassenConverse.BoolMat m n),
      StrassenConverse.matWeight (StrassenConverse.kronBool (StrassenConverse.idBoolMat N) B) =
        N * StrassenConverse.matWeight B) ∧
    (∀ {m n r : Nat} (N : Nat) (B : StrassenConverse.BoolMat m n),
      StrassenConverse.HasSumRankLe B r →
        StrassenConverse.HasSumRankLe (StrassenConverse.kronBool (StrassenConverse.idBoolMat N) B) (N * r)) ∧
    (∀ {m n r : Nat} (N : Nat) (B : StrassenConverse.BoolMat m n),
      (∀ k < r, ¬ StrassenConverse.HasSumRankLe B k) →
        ∀ k < N * r, ¬ StrassenConverse.HasSumRankLe (StrassenConverse.kronBool (StrassenConverse.idBoolMat N) B) k) ∧
    (StrassenConverse.matWeight StrassenConverse.derange3 = 6 ∧
     StrassenConverse.HasSumRankLe StrassenConverse.derange3 3 ∧
     (∀ k < 3, ¬ StrassenConverse.HasSumRankLe StrassenConverse.derange3 k)) ∧
    (∀ N : Nat,
      StrassenConverse.matWeight (StrassenConverse.kronBool (StrassenConverse.idBoolMat N) StrassenConverse.derange3) = 6 * N ∧
      StrassenConverse.HasSumRankLe (StrassenConverse.kronBool (StrassenConverse.idBoolMat N) StrassenConverse.derange3) (3 * N) ∧
      (∀ k < 3 * N, ¬ StrassenConverse.HasSumRankLe (StrassenConverse.kronBool (StrassenConverse.idBoolMat N) StrassenConverse.derange3) k) ∧
      ∀ φ : StrassenConverse.RatSpectralPoint StrassenConverse.TensorProfile.ops,
        φ.eval ⟨3 * N, 3 * N, 6 * N, 3 * N⟩ = (N : Rat) * φ.eval ⟨3, 3, 6, 3⟩) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro m n N B
    rw [matWeight_eq, kronBool_eq, idBoolMat_eq, matWeight_eq]
    exact StrassenPositivstellensatz.matWeight_kron_id N B
  · intro m n r N B hB
    rw [hasSumRankLe_iff, kronBool_eq, idBoolMat_eq]
    exact StrassenPositivstellensatz.rank_sum_id_kron_upper B ((hasSumRankLe_iff B r).mp hB)
  · intro m n r N B hlow k hk
    rw [hasSumRankLe_iff, kronBool_eq, idBoolMat_eq]
    exact StrassenPositivstellensatz.rank_sum_id_kron_lower B
      (fun j hj => by rw [← hasSumRankLe_iff]; exact hlow j hj) k hk
  · refine ⟨?_, ?_, ?_⟩
    · rw [matWeight_eq, derange3_eq]; exact StrassenPositivstellensatz.derange3_weight
    · rw [hasSumRankLe_iff, derange3_eq]; exact StrassenPositivstellensatz.derange3_rank_upper
    · intro k hk; rw [hasSumRankLe_iff, derange3_eq]; exact StrassenPositivstellensatz.derange3_rank_lower k hk
  · intro N
    have hex := StrassenPositivstellensatz.sumOrGap_kron_id_derange3_exact N
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [matWeight_eq, kronBool_eq, idBoolMat_eq, derange3_eq, Nat.mul_comm 6 N]; exact hex.2.2.1
    · rw [hasSumRankLe_iff, kronBool_eq, idBoolMat_eq, derange3_eq, Nat.mul_comm 3 N]; exact hex.1
    · intro k hk
      rw [hasSumRankLe_iff, kronBool_eq, idBoolMat_eq, derange3_eq]
      exact hex.2.1 k (by omega)
    · intro φ
      have hlin := StrassenPositivstellensatz.sumOrGap_kron_id_spectral_linear N (toTPPoint φ)
      have hlin' : ofRatQ (toRatQ (φ.eval (ofTP (StrassenPositivstellensatz.sumOrGapProfile (N * 3) (N * 3)
            (StrassenPositivstellensatz.matWeight (StrassenPositivstellensatz.kronBool
              (StrassenPositivstellensatz.idBoolMat N) StrassenPositivstellensatz.derange3)) (N * 3))))) =
          ofRatQ (RatQ.mul (RatQ.ofNat N) (toRatQ (φ.eval ⟨3, 3, 6, 3⟩))) :=
        (ofRatQ_eq_iff _ _).mpr hlin
      rw [ofRatQ_toRatQ, ofRatQ_mul, ofRatQ_ofNat, ofRatQ_toRatQ] at hlin'
      have hprof : ofTP (StrassenPositivstellensatz.sumOrGapProfile (N * 3) (N * 3)
          (StrassenPositivstellensatz.matWeight (StrassenPositivstellensatz.kronBool
            (StrassenPositivstellensatz.idBoolMat N) StrassenPositivstellensatz.derange3)) (N * 3)) =
          ⟨3 * N, 3 * N, 6 * N, 3 * N⟩ := by
        rw [hex.2.2.1]
        show StrassenConverse.TensorProfile.mk (N * 3) (N * 3) (N * 6) (N * 3) = ⟨3 * N, 3 * N, 6 * N, 3 * N⟩
        congr 1 <;> omega
      rw [hprof] at hlin'
      exact hlin'

private theorem move2U_eq : (fun k => toTP (StrassenConverse.move2U k)) = StrassenPositivstellensatz.move2U := by
  funext k; match k with | ⟨0, _⟩ | ⟨1, _⟩ => rfl

private theorem move2V_eq : (fun k => toTP (StrassenConverse.move2V k)) = StrassenPositivstellensatz.move2V := by
  funext k; match k with | ⟨0, _⟩ | ⟨1, _⟩ => rfl

theorem two_move_pareto_boundary :
    (∀ a b : Nat, StrassenConverse.TensorProfile.CatalyticConeDom
        StrassenConverse.move2U StrassenConverse.move2V ⟨0, 0, 1, 1⟩ ⟨a, b, 0, 0⟩ ↔ 19 ≤ a ∧ 19 ≤ b) ∧
    StrassenConverse.TensorProfile.CatalyticConeDom
      StrassenConverse.move2U StrassenConverse.move2V ⟨0, 0, 1, 1⟩ ⟨19, 19, 0, 0⟩ ∧
    StrassenConverse.TensorProfile.SpectralConeSeparator
      StrassenConverse.move2U StrassenConverse.move2V ⟨0, 0, 1, 1⟩ ⟨18, 18, 0, 0⟩ := by
  have h := StrassenPositivstellensatz.two_move_pareto_boundary
  refine ⟨?_, ?_, ?_⟩
  · intro a b
    rw [catalyticConeDom_iff, move2U_eq, move2V_eq]
    exact h.1 a b
  · rw [catalyticConeDom_iff, move2U_eq, move2V_eq]
    exact h.2.1
  · rw [spectralConeSeparator_iff, move2U_eq, move2V_eq]
    exact h.2.2

theorem z2_parity_and_zero_catalyst_obstructions :
    ((∀ φ : StrassenConverse.RatSpectralPoint StrassenConverse.Z2Semiring.ops, φ.eval ⟨0, 2⟩ ≤ φ.eval ⟨3, 0⟩) ∧
     (∀ n : Nat, StrassenConverse.Z2Semiring.ops.le
       (StrassenConverse.Z2Semiring.ops.mul (StrassenConverse.Z2Semiring.ops.pow ⟨0, 2⟩ n) StrassenConverse.Z2Semiring.catalyst)
       (StrassenConverse.Z2Semiring.ops.mul (StrassenConverse.Z2Semiring.ops.pow ⟨3, 0⟩ n) StrassenConverse.Z2Semiring.catalyst)) ∧
     (∀ k : Nat, ¬ StrassenConverse.Z2Semiring.ops.le
       (StrassenConverse.Z2Semiring.ops.pow ⟨0, 2⟩ (2 * k + 1))
       (StrassenConverse.Z2Semiring.ops.pow ⟨3, 0⟩ (2 * k + 1)))) ∧
    ((∀ n : Nat, StrassenConverse.TensorProfile.ops.le
       (StrassenConverse.TensorProfile.ops.mul (StrassenConverse.TensorProfile.ops.pow StrassenConverse.mm222NaiveProfile n) ⟨1, 1, 1, 0⟩)
       (StrassenConverse.TensorProfile.ops.mul (StrassenConverse.TensorProfile.ops.pow StrassenConverse.mm222Profile n) ⟨1, 1, 1, 0⟩)) ∧
     ∃ φ : StrassenConverse.RatSpectralPoint StrassenConverse.TensorProfile.ops,
       φ.eval StrassenConverse.mm222Profile < φ.eval StrassenConverse.mm222NaiveProfile) := by
  have hz := StrassenPositivstellensatz.z2_parity_obstruction
  have hc := StrassenPositivstellensatz.zero_catalyst_collapse
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [z2_forall_spec_iff]; exact hz.1
  · intro n
    have hn := hz.2.1 n
    have hp1 : toZ2 (StrassenConverse.Z2Semiring.ops.pow ⟨0, 2⟩ n) =
        StrassenPositivstellensatz.Z2Semiring.semiring.pow ⟨0, 2⟩ n := toZ2_pow ⟨0, 2⟩ n
    have hp2 : toZ2 (StrassenConverse.Z2Semiring.ops.pow ⟨3, 0⟩ n) =
        StrassenPositivstellensatz.Z2Semiring.semiring.pow ⟨3, 0⟩ n := toZ2_pow ⟨3, 0⟩ n
    rw [← hp1, ← hp2] at hn
    exact hn
  · intro k hbad
    apply hz.2.2 k
    have hp1 : toZ2 (StrassenConverse.Z2Semiring.ops.pow ⟨0, 2⟩ (2 * k + 1)) =
        StrassenPositivstellensatz.Z2Semiring.semiring.pow ⟨0, 2⟩ (2 * k + 1) := toZ2_pow ⟨0, 2⟩ (2 * k + 1)
    have hp2 : toZ2 (StrassenConverse.Z2Semiring.ops.pow ⟨3, 0⟩ (2 * k + 1)) =
        StrassenPositivstellensatz.Z2Semiring.semiring.pow ⟨3, 0⟩ (2 * k + 1) := toZ2_pow ⟨3, 0⟩ (2 * k + 1)
    rw [← hp1, ← hp2]
    exact hbad
  · intro n
    have hn := hc.1 n
    have hp1 : toTP (StrassenConverse.TensorProfile.ops.pow StrassenConverse.mm222NaiveProfile n) =
        StrassenPositivstellensatz.mm222NaiveProfile.pow n := toTP_pow StrassenConverse.mm222NaiveProfile n
    have hp2 : toTP (StrassenConverse.TensorProfile.ops.pow StrassenConverse.mm222Profile n) =
        StrassenPositivstellensatz.mm222Profile.pow n := toTP_pow StrassenConverse.mm222Profile n
    rw [← hp1, ← hp2] at hn
    exact hn
  · refine ⟨ofTPPoint StrassenPositivstellensatz.TensorProfile.rankBoundPoint, ?_⟩
    exact (ofRatQ_lt_iff _ _).mpr hc.2

private theorem signedChar_eq (x : StrassenConverse.Z2Semiring) :
    StrassenConverse.signedChar x = ofRatQ (StrassenPositivstellensatz.signedChar (toZ2 x)) := by
  unfold StrassenConverse.signedChar StrassenPositivstellensatz.signedChar toZ2
  rw [ofRatQ_ofInt, Rat.intCast_sub, Rat.intCast_natCast, Rat.intCast_natCast]

private theorem two_inv_eq : (2 : Rat)⁻¹ = mkRat 1 2 := by
  apply Rat.inv_eq_of_mul_eq_one
  have h2 : (2 : Rat) = mkRat 2 1 := by decide
  have h1 : (1 : Rat) = mkRat 1 1 := by decide
  rw [h2, Rat.mkRat_mul_mkRat, h1]
  exact (Rat.mkRat_eq_iff (by decide) (by decide)).mpr (by decide)

private theorem avgFunctional_eq (x : StrassenConverse.TensorProfile) :
    StrassenConverse.avgFunctional x = ofRatQ (StrassenPositivstellensatz.avgFunctional (toTP x)) := by
  unfold StrassenConverse.avgFunctional StrassenPositivstellensatz.avgFunctional toTP
  have hdiv : StrassenPositivstellensatz.RatQ.div (RatQ.ofNat (x.r1 + x.rankBound)) (RatQ.ofNat 2) =
      RatQ.mul (RatQ.ofNat (x.r1 + x.rankBound)) ⟨1, 2, by decide⟩ := rfl
  rw [hdiv, ofRatQ_mul, ofRatQ_ofNat, Rat.div_def, two_inv_eq]
  rfl

theorem signed_and_nonsubmult_obstructions :
    (StrassenConverse.signedChar StrassenConverse.Z2Semiring.ops.zero = 0 ∧
     StrassenConverse.signedChar StrassenConverse.Z2Semiring.ops.one = 1 ∧
     (∀ a b, StrassenConverse.signedChar (StrassenConverse.Z2Semiring.ops.add a b) =
       StrassenConverse.signedChar a + StrassenConverse.signedChar b) ∧
     (∀ a b, StrassenConverse.signedChar (StrassenConverse.Z2Semiring.ops.mul a b) =
       StrassenConverse.signedChar a * StrassenConverse.signedChar b) ∧
     StrassenConverse.signedChar ⟨0, 1⟩ < 0 ∧
     (StrassenConverse.Z2Semiring.ops.le ⟨1, 0⟩ ⟨1, 2⟩ ∧
      StrassenConverse.signedChar ⟨1, 2⟩ < StrassenConverse.signedChar ⟨1, 0⟩) ∧
     (StrassenConverse.signedChar ⟨0, 3⟩ < StrassenConverse.signedChar ⟨2, 0⟩ ∧
      StrassenConverse.signedChar (StrassenConverse.Z2Semiring.ops.mul ⟨2, 0⟩ ⟨2, 0⟩) <
      StrassenConverse.signedChar (StrassenConverse.Z2Semiring.ops.mul ⟨0, 3⟩ ⟨0, 3⟩))) ∧
    ((∀ x, 0 ≤ StrassenConverse.avgFunctional x) ∧
     StrassenConverse.avgFunctional StrassenConverse.TensorProfile.ops.zero = 0 ∧
     StrassenConverse.avgFunctional StrassenConverse.TensorProfile.ops.one = 1 ∧
     (∀ x y, StrassenConverse.avgFunctional (StrassenConverse.TensorProfile.ops.add x y) =
       StrassenConverse.avgFunctional x + StrassenConverse.avgFunctional y) ∧
     (∀ x y, StrassenConverse.TensorProfile.ops.le x y →
       StrassenConverse.avgFunctional x ≤ StrassenConverse.avgFunctional y) ∧
     StrassenConverse.avgFunctional StrassenConverse.mm222Profile * StrassenConverse.avgFunctional StrassenConverse.mm222Profile <
       StrassenConverse.avgFunctional (StrassenConverse.TensorProfile.ops.pow StrassenConverse.mm222Profile 2) ∧
     StrassenConverse.avgFunctional (StrassenConverse.TensorProfile.ops.pow StrassenConverse.mm222Profile 1) <
       StrassenConverse.avgFunctional (StrassenConverse.TensorProfile.ops.pow (StrassenConverse.TensorProfile.ops.smul 6 StrassenConverse.TensorProfile.ops.one) 1) ∧
     StrassenConverse.avgFunctional (StrassenConverse.TensorProfile.ops.pow StrassenConverse.mm222Profile 2) <
       StrassenConverse.avgFunctional (StrassenConverse.TensorProfile.ops.pow (StrassenConverse.TensorProfile.ops.smul 6 StrassenConverse.TensorProfile.ops.one) 2) ∧
     StrassenConverse.avgFunctional (StrassenConverse.TensorProfile.ops.pow StrassenConverse.mm222Profile 3) <
       StrassenConverse.avgFunctional (StrassenConverse.TensorProfile.ops.pow (StrassenConverse.TensorProfile.ops.smul 6 StrassenConverse.TensorProfile.ops.one) 3) ∧
     StrassenConverse.avgFunctional (StrassenConverse.TensorProfile.ops.pow (StrassenConverse.TensorProfile.ops.smul 6 StrassenConverse.TensorProfile.ops.one) 4) <
       StrassenConverse.avgFunctional (StrassenConverse.TensorProfile.ops.pow StrassenConverse.mm222Profile 4)) := by
  have hs := StrassenPositivstellensatz.signed_hom_breaks_monotonicity_and_powers
  have ha := StrassenPositivstellensatz.non_submultiplicative_breaks_power_separation
  constructor
  · refine ⟨?_, ?_, ?_, ?_, ?_, ⟨hs.2.2.2.2.2.1.1, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [signedChar_eq, ← ofRatQ_zero, ofRatQ_eq_iff]; exact hs.1
    · rw [signedChar_eq, ← ofRatQ_one, ofRatQ_eq_iff]; exact hs.2.1
    · intro a b; rw [signedChar_eq, signedChar_eq, signedChar_eq, ← ofRatQ_add, ofRatQ_eq_iff]; exact hs.2.2.1 (toZ2 a) (toZ2 b)
    · intro a b; rw [signedChar_eq, signedChar_eq, signedChar_eq, ← ofRatQ_mul, ofRatQ_eq_iff]; exact hs.2.2.2.1 (toZ2 a) (toZ2 b)
    · rw [signedChar_eq, ← ofRatQ_zero, ofRatQ_lt_iff]; exact hs.2.2.2.2.1
    · rw [signedChar_eq, signedChar_eq, ofRatQ_lt_iff]; exact hs.2.2.2.2.2.1.2
    · rw [signedChar_eq, signedChar_eq, ofRatQ_lt_iff]; exact hs.2.2.2.2.2.2.1
    · rw [signedChar_eq, signedChar_eq, ofRatQ_lt_iff]; exact hs.2.2.2.2.2.2.2
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x; rw [avgFunctional_eq, ← ofRatQ_zero, ofRatQ_le_iff]; exact ha.1 (toTP x)
    · rw [avgFunctional_eq, ← ofRatQ_zero, ofRatQ_eq_iff]; exact ha.2.1
    · rw [avgFunctional_eq, ← ofRatQ_one, ofRatQ_eq_iff]; exact ha.2.2.1
    · intro x y; rw [avgFunctional_eq, avgFunctional_eq, avgFunctional_eq, ← ofRatQ_add, ofRatQ_eq_iff]; exact ha.2.2.2.1 (toTP x) (toTP y)
    · intro x y hxy; rw [avgFunctional_eq, avgFunctional_eq, ofRatQ_le_iff]; exact ha.2.2.2.2.1 (toTP x) (toTP y) hxy
    · rw [avgFunctional_eq, avgFunctional_eq, ← ofRatQ_mul, ofRatQ_lt_iff]; exact ha.2.2.2.2.2.1
    · rw [avgFunctional_eq, avgFunctional_eq, ofRatQ_lt_iff]; exact ha.2.2.2.2.2.2.1
    · rw [avgFunctional_eq, avgFunctional_eq, ofRatQ_lt_iff]; exact ha.2.2.2.2.2.2.2.1
    · rw [avgFunctional_eq, avgFunctional_eq, ofRatQ_lt_iff]; exact ha.2.2.2.2.2.2.2.2.1
    · rw [avgFunctional_eq, avgFunctional_eq, ofRatQ_lt_iff]; exact ha.2.2.2.2.2.2.2.2.2

private theorem move1U_eq : (fun k => toTP (StrassenConverse.move1U k)) = StrassenPositivstellensatz.moveU := by
  funext k; rfl

private theorem move1V_eq : (fun k => toTP (StrassenConverse.move1V k)) = StrassenPositivstellensatz.moveV := by
  funext k; rfl

theorem farkas_scaling_necessity_and_boundary_obstruction :
    (∀ q : Fin 1 → Nat, ¬ StrassenConverse.TensorProfile.ops.le
      (StrassenConverse.TensorProfile.ops.add (StrassenConverse.TensorProfile.ops.smul 1 ⟨0, 0, 0, 1⟩)
        (StrassenConverse.TensorProfile.sumProfile (fun k => StrassenConverse.TensorProfile.ops.smul (q k) (StrassenConverse.move1V k))))
      (StrassenConverse.TensorProfile.ops.add (StrassenConverse.TensorProfile.ops.smul 1 ⟨2, 2, 2, 0⟩)
        (StrassenConverse.TensorProfile.sumProfile (fun k => StrassenConverse.TensorProfile.ops.smul (q k) (StrassenConverse.move1U k))))) ∧
    StrassenConverse.TensorProfile.CatalyticConeDom StrassenConverse.move1U StrassenConverse.move1V ⟨0, 0, 0, 1⟩ ⟨2, 2, 2, 0⟩ ∧
    (∀ w : Fin 4 → Rat, (∀ j, 0 ≤ w j) →
      (∀ k : Fin 1, StrassenConverse.TensorProfile.weightedSpectral w (StrassenConverse.move1U k) ≤
        StrassenConverse.TensorProfile.weightedSpectral w (StrassenConverse.move1V k)) →
      StrassenConverse.TensorProfile.weightedSpectral w ⟨0, 0, 0, 1⟩ ≤
        StrassenConverse.TensorProfile.weightedSpectral w ⟨2, 2, 2, 0⟩) ∧
    StrassenConverse.TensorProfile.SpectralConeSeparator StrassenConverse.move1U StrassenConverse.move1V ⟨0, 0, 0, 2⟩ ⟨1, 1, 1, 0⟩ ∧
    ¬ StrassenConverse.TensorProfile.CatalyticConeDom StrassenConverse.move1U StrassenConverse.move1V ⟨0, 0, 0, 2⟩ ⟨1, 1, 1, 0⟩ := by
  have h := StrassenPositivstellensatz.farkas_scaling_necessity_and_boundary_obstruction
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro q hbad
    apply h.1 q
    have hL : toTP (StrassenConverse.TensorProfile.ops.add (StrassenConverse.TensorProfile.ops.smul 1 ⟨0, 0, 0, 1⟩)
        (StrassenConverse.TensorProfile.sumProfile (fun k => StrassenConverse.TensorProfile.ops.smul (q k) (StrassenConverse.move1V k)))) =
        StrassenPositivstellensatz.TensorProfile.add (StrassenPositivstellensatz.TensorProfile.smul 1 ⟨0, 0, 0, 1⟩)
          (StrassenPositivstellensatz.TensorProfile.sumProfile 1 (fun k => StrassenPositivstellensatz.TensorProfile.smul (q k) (StrassenPositivstellensatz.moveV k))) := by
      show StrassenPositivstellensatz.TensorProfile.add (toTP (StrassenConverse.TensorProfile.ops.smul 1 ⟨0, 0, 0, 1⟩))
        (toTP (StrassenConverse.TensorProfile.sumProfile (fun k => StrassenConverse.TensorProfile.ops.smul (q k) (StrassenConverse.move1V k)))) = _
      rw [toTP_smul, toTP_sumProfile]
      have hf : (fun k => toTP (StrassenConverse.TensorProfile.ops.smul (q k) (StrassenConverse.move1V k))) =
          (fun k => StrassenPositivstellensatz.TensorProfile.smul (q k) (StrassenPositivstellensatz.moveV k)) := by
        funext k; exact toTP_smul (q k) (StrassenConverse.move1V k)
      rw [hf]; rfl
    have hR : toTP (StrassenConverse.TensorProfile.ops.add (StrassenConverse.TensorProfile.ops.smul 1 ⟨2, 2, 2, 0⟩)
        (StrassenConverse.TensorProfile.sumProfile (fun k => StrassenConverse.TensorProfile.ops.smul (q k) (StrassenConverse.move1U k)))) =
        StrassenPositivstellensatz.TensorProfile.add (StrassenPositivstellensatz.TensorProfile.smul 1 ⟨2, 2, 2, 0⟩)
          (StrassenPositivstellensatz.TensorProfile.sumProfile 1 (fun k => StrassenPositivstellensatz.TensorProfile.smul (q k) (StrassenPositivstellensatz.moveU k))) := by
      show StrassenPositivstellensatz.TensorProfile.add (toTP (StrassenConverse.TensorProfile.ops.smul 1 ⟨2, 2, 2, 0⟩))
        (toTP (StrassenConverse.TensorProfile.sumProfile (fun k => StrassenConverse.TensorProfile.ops.smul (q k) (StrassenConverse.move1U k)))) = _
      rw [toTP_smul, toTP_sumProfile]
      have hf : (fun k => toTP (StrassenConverse.TensorProfile.ops.smul (q k) (StrassenConverse.move1U k))) =
          (fun k => StrassenPositivstellensatz.TensorProfile.smul (q k) (StrassenPositivstellensatz.moveU k)) := by
        funext k; exact toTP_smul (q k) (StrassenConverse.move1U k)
      rw [hf]; rfl
    change StrassenPositivstellensatz.TensorProfile.le
      (toTP (StrassenConverse.TensorProfile.ops.add (StrassenConverse.TensorProfile.ops.smul 1 ⟨0, 0, 0, 1⟩)
        (StrassenConverse.TensorProfile.sumProfile (fun k => StrassenConverse.TensorProfile.ops.smul (q k) (StrassenConverse.move1V k)))))
      (toTP (StrassenConverse.TensorProfile.ops.add (StrassenConverse.TensorProfile.ops.smul 1 ⟨2, 2, 2, 0⟩)
        (StrassenConverse.TensorProfile.sumProfile (fun k => StrassenConverse.TensorProfile.ops.smul (q k) (StrassenConverse.move1U k))))) at hbad
    rw [hL, hR] at hbad
    exact hbad
  · rw [catalyticConeDom_iff, move1U_eq, move1V_eq]; exact h.2.1
  · rw [cone_forall_w_iff]
    exact h.2.2.1
  · rw [spectralConeSeparator_iff, move1U_eq, move1V_eq]; exact h.2.2.2.1
  · rw [catalyticConeDom_iff, move1U_eq, move1V_eq]; exact h.2.2.2.2

end StrassenBridge

end
