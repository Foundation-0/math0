/-
Copyright (c) 2026 Ahraz Arifuddin.
Released under Apache 2.0 license.
-/
module

public import AllRFussCatalan.Defs
public import AllRFussCatalan.ColumnsK1ToK8

@[expose] public section

namespace FussCatalanBridge

open FussCatalanQuasimodular

/-! ### Block 1: Field Isomorphism `RatQ ≃ Rat` -/

def ofRatQ (q : AllRFussCatalan.RatQ) : Rat := mkRat q.num q.den

def toRatQ (q : Rat) : AllRFussCatalan.RatQ :=
  AllRFussCatalan.RatQ.mkNorm q.num q.den q.den_pos

theorem ofRatQ_mkNorm (n : Int) (d : Nat) (hd : 0 < d) :
    ofRatQ (AllRFussCatalan.RatQ.mkNorm n d hd) = mkRat n d := by
  unfold ofRatQ
  rw [Rat.mkRat_eq_iff (Nat.ne_of_gt (AllRFussCatalan.RatQ.mkNorm n d hd).den_pos) (Nat.ne_of_gt hd)]
  exact AllRFussCatalan.RatQ.mkNorm_cross n d hd

theorem ofRatQ_toRatQ (q : Rat) : ofRatQ (toRatQ q) = q := by
  unfold toRatQ
  rw [ofRatQ_mkNorm, Rat.mkRat_self]

theorem toRatQ_ofRatQ (q : AllRFussCatalan.RatQ) : toRatQ (ofRatQ q) = q := by
  unfold toRatQ
  rw [AllRFussCatalan.RatQ.mkNorm_eq_iff]
  have h := Rat.mkRat_self (ofRatQ q)
  unfold ofRatQ at h
  exact (Rat.mkRat_eq_iff (Nat.ne_of_gt (ofRatQ q).den_pos) (Nat.ne_of_gt q.den_pos)).mp h

theorem ofRatQ_inj {a b : AllRFussCatalan.RatQ} (h : ofRatQ a = ofRatQ b) : a = b := by
  rw [← toRatQ_ofRatQ a, ← toRatQ_ofRatQ b, h]

theorem ofRatQ_ofInt (n : Int) : ofRatQ (AllRFussCatalan.RatQ.ofInt n) = (n : Rat) := by
  change mkRat n 1 = (n : Rat)
  exact Rat.mkRat_self (n : Rat)

theorem ofRatQ_ofNat (n : Nat) : ofRatQ (AllRFussCatalan.RatQ.ofNat n) = (n : Rat) :=
  ofRatQ_ofInt (n : Int)

theorem ofRatQ_zero : ofRatQ 0 = 0 := ofRatQ_ofNat 0

theorem ofRatQ_one : ofRatQ 1 = 1 := ofRatQ_ofNat 1
theorem ofRatQ_num (n : Nat) : ofRatQ (OfNat.ofNat n) = OfNat.ofNat n := (ofRatQ_ofNat n).trans Rat.natCast_ofNat

theorem ofRatQ_ofFrac (n : Int) (d : Nat) (hd : 0 < d) :
    ofRatQ (AllRFussCatalan.RatQ.ofFrac n d) = (n : Rat) / ((d : Nat) : Rat) := by
  unfold AllRFussCatalan.RatQ.ofFrac
  simp only [hd, dite_true]
  rw [ofRatQ_mkNorm, Rat.mkRat_eq_div]

theorem ofRatQ_add (a b : AllRFussCatalan.RatQ) : ofRatQ (a + b) = ofRatQ a + ofRatQ b := by
  change ofRatQ (AllRFussCatalan.RatQ.mkNorm
    (a.num * (b.den : Int) + b.num * (a.den : Int)) (a.den * b.den) (Nat.mul_pos a.den_pos b.den_pos)) =
    mkRat a.num a.den + mkRat b.num b.den
  rw [ofRatQ_mkNorm, Rat.mkRat_add_mkRat a.num b.num (Nat.ne_of_gt a.den_pos) (Nat.ne_of_gt b.den_pos)]

theorem ofRatQ_neg (a : AllRFussCatalan.RatQ) : ofRatQ (-a) = -(ofRatQ a) := by
  change mkRat (-a.num) a.den = -(mkRat a.num a.den)
  rw [Rat.neg_mkRat]

theorem ofRatQ_sub (a b : AllRFussCatalan.RatQ) : ofRatQ (a - b) = ofRatQ a - ofRatQ b := by
  rw [Rat.sub_eq_add_neg]
  exact (ofRatQ_add a (-b)).trans (congrArg (fun x => ofRatQ a + x) (ofRatQ_neg b))

theorem ofRatQ_mul (a b : AllRFussCatalan.RatQ) : ofRatQ (a * b) = ofRatQ a * ofRatQ b := by
  change ofRatQ (AllRFussCatalan.RatQ.mkNorm
    (a.num * b.num) (a.den * b.den) (Nat.mul_pos a.den_pos b.den_pos)) =
    mkRat a.num a.den * mkRat b.num b.den
  rw [ofRatQ_mkNorm, Rat.mkRat_mul_mkRat]

theorem ofRatQ_inv (a : AllRFussCatalan.RatQ) : ofRatQ (AllRFussCatalan.RatQ.inv a) = (ofRatQ a)⁻¹ := by
  by_cases ha : a = 0
  · subst ha
    change ofRatQ 0 = (ofRatQ 0)⁻¹
    rw [ofRatQ_zero, Rat.inv_zero]
  · have h1 : ofRatQ a * ofRatQ (AllRFussCatalan.RatQ.inv a) = 1 := by
      rw [← ofRatQ_mul, AllRFussCatalan.RatQ.mul_inv_cancel a ha, ofRatQ_one]
    exact (Rat.inv_eq_of_mul_eq_one h1).symm

theorem ofRatQ_div (a b : AllRFussCatalan.RatQ) : ofRatQ (a / b) = ofRatQ a / ofRatQ b := by
  change ofRatQ (a * AllRFussCatalan.RatQ.inv b) = ofRatQ a / ofRatQ b
  rw [ofRatQ_mul, ofRatQ_inv, Rat.div_def]

theorem ofRatQ_pow (a : AllRFussCatalan.RatQ) (n : Nat) : ofRatQ (a ^ n) = (ofRatQ a) ^ n := by
  induction n with
  | zero => rw [Rat.pow_zero]; exact ofRatQ_one
  | succ k ih =>
    change ofRatQ (a * a ^ k) = (ofRatQ a) ^ (k + 1)
    rw [ofRatQ_mul, ih, Rat.pow_succ, Rat.mul_comm]

theorem toRatQ_zero : toRatQ 0 = 0 := ofRatQ_inj (by rw [ofRatQ_toRatQ, ofRatQ_zero])
theorem toRatQ_one : toRatQ 1 = 1 := ofRatQ_inj (by rw [ofRatQ_toRatQ, ofRatQ_one])
theorem toRatQ_natCast (n : Nat) : toRatQ (n : Rat) = AllRFussCatalan.RatQ.ofNat n :=
  ofRatQ_inj (by rw [ofRatQ_toRatQ, ofRatQ_ofNat])
theorem toRatQ_add (a b : Rat) : toRatQ (a + b) = toRatQ a + toRatQ b :=
  ofRatQ_inj (by rw [ofRatQ_toRatQ, ofRatQ_add, ofRatQ_toRatQ, ofRatQ_toRatQ])
theorem toRatQ_neg (a : Rat) : toRatQ (-a) = -(toRatQ a) :=
  ofRatQ_inj (by rw [ofRatQ_toRatQ, ofRatQ_neg, ofRatQ_toRatQ])
theorem toRatQ_sub (a b : Rat) : toRatQ (a - b) = toRatQ a - toRatQ b :=
  ofRatQ_inj (by rw [ofRatQ_toRatQ, ofRatQ_sub, ofRatQ_toRatQ, ofRatQ_toRatQ])
theorem toRatQ_mul (a b : Rat) : toRatQ (a * b) = toRatQ a * toRatQ b :=
  ofRatQ_inj (by rw [ofRatQ_toRatQ, ofRatQ_mul, ofRatQ_toRatQ, ofRatQ_toRatQ])
theorem toRatQ_inv (a : Rat) : toRatQ (a⁻¹) = AllRFussCatalan.RatQ.inv (toRatQ a) :=
  ofRatQ_inj (by rw [ofRatQ_toRatQ, ofRatQ_inv, ofRatQ_toRatQ])
theorem toRatQ_div (a b : Rat) : toRatQ (a / b) = toRatQ a / toRatQ b :=
  ofRatQ_inj (by rw [ofRatQ_toRatQ, ofRatQ_div, ofRatQ_toRatQ, ofRatQ_toRatQ])

theorem fact_eq (n : Nat) : AllRFussCatalan.fact n = FussCatalanQuasimodular.fact n := by
  induction n with
  | zero => rfl
  | succ k ih => unfold AllRFussCatalan.fact FussCatalanQuasimodular.fact; rw [ih]

theorem ofRatQ_fallingFact (x : AllRFussCatalan.RatQ) (n : Nat) :
    ofRatQ (AllRFussCatalan.fallingFact x n) = FussCatalanQuasimodular.fallingFact (ofRatQ x) n := by
  induction n with
  | zero => exact ofRatQ_one
  | succ k ih =>
    unfold AllRFussCatalan.fallingFact FussCatalanQuasimodular.fallingFact
    rw [ofRatQ_mul, ih, ofRatQ_sub, ofRatQ_ofNat]

theorem ofRatQ_binomQ (x : AllRFussCatalan.RatQ) (n : Nat) :
    ofRatQ (AllRFussCatalan.binomQ x n) = FussCatalanQuasimodular.binomQ (ofRatQ x) n := by
  unfold AllRFussCatalan.binomQ FussCatalanQuasimodular.binomQ
  rw [ofRatQ_mul, ofRatQ_fallingFact, ofRatQ_inv, ofRatQ_ofNat, fact_eq, Rat.div_def]

theorem ofRatQ_negBinomCoeff (a : AllRFussCatalan.RatQ) (n : Nat) :
    ofRatQ (AllRFussCatalan.negBinomCoeff a n) = FussCatalanQuasimodular.negBinomCoeff (ofRatQ a) n := by
  cases n with
  | zero => exact ofRatQ_one
  | succ m =>
    unfold AllRFussCatalan.negBinomCoeff FussCatalanQuasimodular.negBinomCoeff
    dsimp only
    rw [ofRatQ_binomQ, ofRatQ_add, ofRatQ_ofNat]

theorem ofRatQ_fussCatalan (r : AllRFussCatalan.RatQ) (k : Nat) :
    ofRatQ (AllRFussCatalan.fussCatalan r k) = FussCatalanQuasimodular.fussCatalan (ofRatQ r) k := by
  cases k with
  | zero => exact ofRatQ_one
  | succ m =>
    unfold AllRFussCatalan.fussCatalan FussCatalanQuasimodular.fussCatalan
    dsimp only
    rw [ofRatQ_mul, ofRatQ_inv, ofRatQ_ofNat, ofRatQ_binomQ, ofRatQ_mul, ofRatQ_add, ofRatQ_one,
      ofRatQ_ofNat, Rat.div_def, Rat.mul_comm]

theorem ofRatQ_betaK (r : AllRFussCatalan.RatQ) (k : Nat) :
    ofRatQ (AllRFussCatalan.Quasimodular.betaK r k) = FussCatalanQuasimodular.betaK (ofRatQ r) k := by
  unfold AllRFussCatalan.Quasimodular.betaK FussCatalanQuasimodular.betaK
  rw [ofRatQ_add, ofRatQ_mul, ofRatQ_ofNat, ofRatQ_ofFrac _ 2 (Nat.succ_pos 1)]
  rfl

/-! ### Block 2: Generic `CommQAlg` Bridge (Theorems 1a, 1b, 2b) -/

@[instance_reducible] def toInternalCommQAlg {R : Type} [CommQAlgOps R] [IsCommQAlg R] : AllRFussCatalan.CommQAlg R where
  zero := CommQAlgOps.zero
  one := CommQAlgOps.one
  add := CommQAlgOps.add
  neg := CommQAlgOps.neg
  mul := CommQAlgOps.mul
  smulQ q a := CommQAlgOps.smul (ofRatQ q) a
  add_assoc := IsCommQAlg.add_assoc
  add_comm := IsCommQAlg.add_comm
  zero_add := IsCommQAlg.zero_add
  add_neg := IsCommQAlg.add_neg
  mul_assoc := IsCommQAlg.mul_assoc
  mul_comm := IsCommQAlg.mul_comm
  one_mul := IsCommQAlg.one_mul
  left_distrib := IsCommQAlg.left_distrib
  one_smulQ a := by rw [ofRatQ_one]; exact IsCommQAlg.one_smul a
  zero_smulQ a := by rw [ofRatQ_zero]; exact IsCommQAlg.zero_smul a
  smulQ_add q a b := IsCommQAlg.smul_add (ofRatQ q) a b
  add_smulQ p q a := by rw [ofRatQ_add]; exact IsCommQAlg.add_smul (ofRatQ p) (ofRatQ q) a
  mul_smulQ p q a := by rw [ofRatQ_mul]; exact IsCommQAlg.mul_smul (ofRatQ p) (ofRatQ q) a
  smulQ_mul_left q a b := IsCommQAlg.smul_mul_left (ofRatQ q) a b

section GenericFPS
variable {R : Type} [CommQAlgOps R] [IsCommQAlg R]

local instance : AllRFussCatalan.CommQAlg R := toInternalCommQAlg

theorem finSum_bridge (n : Nat) (f : Nat → R) :
    @AllRFussCatalan.CommQAlg.finSum R toInternalCommQAlg n f = CommQAlgOps.finSum n f := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change CommQAlgOps.add (@AllRFussCatalan.CommQAlg.finSum R toInternalCommQAlg k f) (f k) =
      CommQAlgOps.add (CommQAlgOps.finSum k f) (f k)
    rw [ih]

theorem fps_one_bridge : (@AllRFussCatalan.FPS.one R toInternalCommQAlg) = FPS.one := by
  funext n; cases n <;> rfl
theorem fps_X_bridge : (@AllRFussCatalan.FPS.X R toInternalCommQAlg) = FPS.X := by
  funext n; cases n with | zero => rfl | succ k => cases k <;> rfl
theorem fps_add_bridge (f g : FPS R) :
    (@AllRFussCatalan.FPS.add R toInternalCommQAlg f g) = FPS.add f g := rfl
theorem fps_sub_bridge (f g : FPS R) :
    (@AllRFussCatalan.FPS.sub R toInternalCommQAlg f g) = FPS.sub f g := rfl

theorem fps_smul_bridge (q : AllRFussCatalan.RatQ) (f : FPS R) :
    (@AllRFussCatalan.FPS.smulQ R toInternalCommQAlg q f) = FPS.smul (ofRatQ q) f := rfl

theorem fps_mul_bridge (f g : FPS R) :
    (@AllRFussCatalan.FPS.mul R toInternalCommQAlg f g) = FPS.mul f g := by
  funext n
  exact finSum_bridge (n + 1) (fun i => CommQAlgOps.mul (f i) (g (n - i)))

theorem fps_pow_bridge (f : FPS R) (k : Nat) :
    (@AllRFussCatalan.FPS.pow R toInternalCommQAlg f k) = FPS.pow f k := by
  induction k with
  | zero => exact fps_one_bridge
  | succ m ih =>
    unfold AllRFussCatalan.FPS.pow FPS.pow
    rw [ih, fps_mul_bridge]

theorem fps_comp_bridge (f g : FPS R) :
    (@AllRFussCatalan.FPS.comp R toInternalCommQAlg f g) = FPS.comp f g := by
  funext n
  unfold AllRFussCatalan.FPS.comp FPS.comp
  rw [finSum_bridge]
  congr 1; funext j; rw [fps_pow_bridge]; rfl

theorem fps_deriv_bridge (f : FPS R) :
    (@AllRFussCatalan.FPS.deriv R toInternalCommQAlg f) = FPS.deriv f := by
  funext n
  change CommQAlgOps.smul (ofRatQ (AllRFussCatalan.RatQ.ofNat (n + 1))) (f (n + 1)) =
    CommQAlgOps.smul ((n + 1 : Nat) : Rat) (f (n + 1))
  rw [ofRatQ_ofNat]

theorem fps_invUnitPrefix_bridge (f : FPS R) (k : Nat) :
    (@AllRFussCatalan.FPS.invUnitPrefix R toInternalCommQAlg f k) = FPS.invUnitPrefix f k := by
  induction k with
  | zero => rfl
  | succ m ih =>
    unfold AllRFussCatalan.FPS.invUnitPrefix FPS.invUnitPrefix
    dsimp only
    rw [ih, finSum_bridge]; rfl

theorem fps_invUnit_bridge (f : FPS R) :
    (@AllRFussCatalan.FPS.invUnit R toInternalCommQAlg f) = FPS.invUnit f := by
  funext n
  unfold AllRFussCatalan.FPS.invUnit FPS.invUnit
  rw [fps_invUnitPrefix_bridge]

theorem fps_logFPS_bridge (f : FPS R) :
    (@AllRFussCatalan.FPS.logFPS R toInternalCommQAlg f) = FPS.logFPS f := by
  funext n
  cases n with
  | zero => rfl
  | succ k =>
    change CommQAlgOps.smul (ofRatQ (AllRFussCatalan.RatQ.inv (AllRFussCatalan.RatQ.ofNat (k + 1))))
      (@AllRFussCatalan.FPS.mul R toInternalCommQAlg
        (@AllRFussCatalan.FPS.deriv R toInternalCommQAlg f)
        (@AllRFussCatalan.FPS.invUnit R toInternalCommQAlg f) k) =
      CommQAlgOps.smul (((k + 1 : Nat) : Rat)⁻¹) (FPS.mul (FPS.deriv f) (FPS.invUnit f) k)
    rw [ofRatQ_inv, ofRatQ_ofNat, fps_mul_bridge, fps_deriv_bridge, fps_invUnit_bridge]

theorem fps_expFPSPrefix_bridge (f : FPS R) (k : Nat) :
    (@AllRFussCatalan.FPS.expFPSPrefix R toInternalCommQAlg f k) = FPS.expFPSPrefix f k := by
  induction k with
  | zero => rfl
  | succ m ih =>
    unfold AllRFussCatalan.FPS.expFPSPrefix FPS.expFPSPrefix
    dsimp only
    change (fun x => if x = m + 1 then
        CommQAlgOps.smul (ofRatQ (AllRFussCatalan.RatQ.inv (AllRFussCatalan.RatQ.ofNat (m + 1))))
          (@AllRFussCatalan.CommQAlg.finSum R toInternalCommQAlg (m + 1)
            (fun i => CommQAlgOps.mul (@AllRFussCatalan.FPS.deriv R toInternalCommQAlg f i)
              (@AllRFussCatalan.FPS.expFPSPrefix R toInternalCommQAlg f m (m - i))))
        else @AllRFussCatalan.FPS.expFPSPrefix R toInternalCommQAlg f m x) = _
    rw [ofRatQ_inv, ofRatQ_ofNat, finSum_bridge, fps_deriv_bridge, ih]

theorem fps_expFPS_bridge (f : FPS R) :
    (@AllRFussCatalan.FPS.expFPS R toInternalCommQAlg f) = FPS.expFPS f := by
  funext n
  unfold AllRFussCatalan.FPS.expFPS FPS.expFPS
  rw [fps_expFPSPrefix_bridge]

theorem fps_rpowFPS_bridge (r : AllRFussCatalan.RatQ) (f : FPS R) :
    (@AllRFussCatalan.FPS.rpowFPS R toInternalCommQAlg r f) = FPS.rpowFPS (ofRatQ r) f := by
  unfold AllRFussCatalan.FPS.rpowFPS FPS.rpowFPS
  rw [fps_expFPS_bridge, fps_smul_bridge, fps_logFPS_bridge]

theorem fps_oneSubInvPow_bridge (a : AllRFussCatalan.RatQ) :
    (@AllRFussCatalan.FPS.oneSubInvPow R toInternalCommQAlg a) = FPS.oneSubInvPow (ofRatQ a) := by
  funext n
  change CommQAlgOps.smul (ofRatQ (AllRFussCatalan.negBinomCoeff a n)) CommQAlgOps.one =
    CommQAlgOps.smul (FussCatalanQuasimodular.negBinomCoeff (ofRatQ a) n) CommQAlgOps.one
  rw [ofRatQ_negBinomCoeff]

theorem isLagrangeFlow_iff_internal (r : Rat) (Φ F : FPS R) :
    IsLagrangeFlow r Φ F ↔
      (F 0 = CommQAlgOps.one ∧
       AllRFussCatalan.FPS.Eqv F
         (@AllRFussCatalan.FPS.comp R toInternalCommQAlg Φ
           (@AllRFussCatalan.FPS.mul R toInternalCommQAlg
             (@AllRFussCatalan.FPS.X R toInternalCommQAlg)
             (@AllRFussCatalan.FPS.rpowFPS R toInternalCommQAlg (toRatQ r) F)))) := by
  unfold IsLagrangeFlow
  rw [fps_comp_bridge, fps_mul_bridge, fps_X_bridge, fps_rpowFPS_bridge, ofRatQ_toRatQ]
  rfl

theorem lagrangeFlow_exists_unique_and_group_proof
    (r s : Rat) (Φ : FPS R) (hΦ0 : Φ 0 = CommQAlgOps.one) :
    (∃ F : FPS R, IsLagrangeFlow r Φ F ∧ ∀ G : FPS R, IsLagrangeFlow r Φ G → FPS.Eqv G F) ∧
    (∀ Fs Frs : FPS R, IsLagrangeFlow s Φ Fs → IsLagrangeFlow (r + s) Φ Frs → IsLagrangeFlow r Fs Frs) := by
  constructor
  · refine ⟨@AllRFussCatalan.LagrangeBurgers.lagrangeFlow R toInternalCommQAlg (toRatQ r) Φ, ?_, ?_⟩
    · rw [isLagrangeFlow_iff_internal]
      exact ⟨AllRFussCatalan.LagrangeBurgers.lagrangeFlow_zero_at (toRatQ r) Φ,
             AllRFussCatalan.LagrangeBurgers.lagrangeFlow_fixed (toRatQ r) Φ hΦ0⟩
    · intro G hG
      rw [isLagrangeFlow_iff_internal] at hG
      exact AllRFussCatalan.LagrangeBurgers.lagrangeFlow_unique (toRatQ r) Φ G hG.1 hG.2
  · intro Fs Frs hFs hFrs
    rw [isLagrangeFlow_iff_internal] at hFs hFrs ⊢
    have hFs_eq : AllRFussCatalan.FPS.Eqv Fs
        (@AllRFussCatalan.LagrangeBurgers.lagrangeFlow R toInternalCommQAlg (toRatQ s) Φ) :=
      AllRFussCatalan.LagrangeBurgers.lagrangeFlow_unique (toRatQ s) Φ Fs hFs.1 hFs.2
    have hFrs_eq : AllRFussCatalan.FPS.Eqv Frs
        (@AllRFussCatalan.LagrangeBurgers.lagrangeFlow R toInternalCommQAlg (toRatQ (r + s)) Φ) :=
      AllRFussCatalan.LagrangeBurgers.lagrangeFlow_unique (toRatQ (r + s)) Φ Frs hFrs.1 hFrs.2
    have hgrp : AllRFussCatalan.FPS.Eqv
        (@AllRFussCatalan.LagrangeBurgers.lagrangeFlow R toInternalCommQAlg (toRatQ r)
          (@AllRFussCatalan.LagrangeBurgers.lagrangeFlow R toInternalCommQAlg (toRatQ s) Φ))
        (@AllRFussCatalan.LagrangeBurgers.lagrangeFlow R toInternalCommQAlg (toRatQ r + toRatQ s) Φ) :=
      AllRFussCatalan.LagrangeBurgers.lagrangeFlow_group (toRatQ r) (toRatQ s) Φ hΦ0
    have hFrs_eq_grp : AllRFussCatalan.FPS.Eqv Frs
        (@AllRFussCatalan.LagrangeBurgers.lagrangeFlow R toInternalCommQAlg (toRatQ r)
          (@AllRFussCatalan.LagrangeBurgers.lagrangeFlow R toInternalCommQAlg (toRatQ s) Φ)) := by
      rw [toRatQ_add] at hFrs_eq
      exact hFrs_eq.trans hgrp.symm
    have hfix_s := AllRFussCatalan.LagrangeBurgers.lagrangeFlow_fixed (toRatQ r)
      (@AllRFussCatalan.LagrangeBurgers.lagrangeFlow R toInternalCommQAlg (toRatQ s) Φ)
      (AllRFussCatalan.LagrangeBurgers.lagrangeFlow_zero_at (toRatQ s) Φ)
    refine ⟨hFrs.1, ?_⟩
    have hcomp_eq := AllRFussCatalan.FPS.comp_congr hFs_eq
      (AllRFussCatalan.FPS.mul_congr (AllRFussCatalan.FPS.Eqv.refl (@AllRFussCatalan.FPS.X R toInternalCommQAlg))
        (AllRFussCatalan.FPS.rpowFPS_congr (toRatQ r) hFrs_eq_grp hFrs.1))
    exact (hFrs_eq_grp.trans hfix_s).trans hcomp_eq.symm

theorem lagrangeFlow_spectral_gap_threshold_proof
    (r : Rat) (g : Nat) (hg : 1 ≤ g) (E F : FPS R) (hE : FPS.VanishesBelow g E)
    (hF : IsLagrangeFlow r (FPS.add (FPS.oneSubInvPow 1) E) F) :
    (∀ m : Nat, m + 1 < g → F (m + 1) = CommQAlgOps.smul (fussCatalan r (m + 1)) CommQAlgOps.one) ∧
    (∀ m : Nat, g ≤ m + 1 → m + 1 < 2 * g →
      F (m + 1) = CommQAlgOps.add (CommQAlgOps.smul (fussCatalan r (m + 1)) CommQAlgOps.one)
        (FPS.mul (FPS.oneSubInvPow (r * ((m + 1 : Nat) : Rat))) E (m + 1))) ∧
    (F (2 * g) = CommQAlgOps.add (CommQAlgOps.add
        (CommQAlgOps.smul (fussCatalan r (2 * g)) CommQAlgOps.one)
        (FPS.mul (FPS.oneSubInvPow (r * ((2 * g : Nat) : Rat))) E (2 * g)))
      (CommQAlgOps.smul ((g : Rat) * r) (CommQAlgOps.mul (E g) (E g)))) := by
  rw [isLagrangeFlow_iff_internal] at hF
  have hΦ_eq : FPS.add (FPS.oneSubInvPow 1) E =
      @AllRFussCatalan.FPS.add R toInternalCommQAlg
        (@AllRFussCatalan.FPS.oneSubInvPow R toInternalCommQAlg 1) E := by
    rw [fps_add_bridge, fps_oneSubInvPow_bridge, ofRatQ_one]
  rw [hΦ_eq] at hF
  have huniq : AllRFussCatalan.FPS.Eqv F
      (@AllRFussCatalan.LagrangeBurgers.lagrangeFlow R toInternalCommQAlg (toRatQ r)
        (@AllRFussCatalan.FPS.add R toInternalCommQAlg
          (@AllRFussCatalan.FPS.oneSubInvPow R toInternalCommQAlg 1) E)) :=
    AllRFussCatalan.LagrangeBurgers.lagrangeFlow_unique (toRatQ r) _ F hF.1 hF.2
  refine ⟨?_, ?_, ?_⟩
  · intro m hkg
    rw [huniq (m + 1)]
    have h := AllRFussCatalan.LagrangeBurgers.lagrangeFlow_zero_defect_window (R := R) (toRatQ r) hg E hE hkg
    rw [h]
    change CommQAlgOps.smul (ofRatQ (AllRFussCatalan.fussCatalan (toRatQ r) (m + 1))) CommQAlgOps.one = _
    rw [ofRatQ_fussCatalan, ofRatQ_toRatQ]
  · intro m hlo hhi
    rw [huniq (m + 1)]
    have h := AllRFussCatalan.LagrangeBurgers.lagrangeFlow_linear_window (R := R) (toRatQ r) hg E hE hlo hhi
    rw [h, fps_mul_bridge, fps_oneSubInvPow_bridge]
    change CommQAlgOps.add (CommQAlgOps.smul (ofRatQ (AllRFussCatalan.fussCatalan (toRatQ r) (m + 1))) CommQAlgOps.one)
      (FPS.mul (FPS.oneSubInvPow (ofRatQ (toRatQ r * AllRFussCatalan.RatQ.ofNat (m + 1)))) E (m + 1)) = _
    rw [ofRatQ_fussCatalan, ofRatQ_mul, ofRatQ_ofNat, ofRatQ_toRatQ]
  · rw [huniq (2 * g)]
    have h := AllRFussCatalan.LagrangeBurgers.lagrangeFlow_quadratic_onset (R := R) (toRatQ r) hg E hE
    dsimp only at h
    rw [h, fps_mul_bridge, fps_oneSubInvPow_bridge]
    change CommQAlgOps.add (CommQAlgOps.add
        (CommQAlgOps.smul (ofRatQ (AllRFussCatalan.fussCatalan (toRatQ r) (2 * g))) CommQAlgOps.one)
        (FPS.mul (FPS.oneSubInvPow (ofRatQ (toRatQ r * AllRFussCatalan.RatQ.ofNat (2 * g)))) E (2 * g)))
      (CommQAlgOps.smul (ofRatQ (AllRFussCatalan.RatQ.ofNat g * toRatQ r)) (CommQAlgOps.mul (E g) (E g))) = _
    rw [ofRatQ_fussCatalan, ofRatQ_mul, ofRatQ_mul, ofRatQ_ofNat, ofRatQ_ofNat, ofRatQ_toRatQ]

theorem covariant_ladder_from_diff_alg_proof
    (θ : R → R)
    (hθ_add : ∀ a b, θ (CommQAlgOps.add a b) = CommQAlgOps.add (θ a) (θ b))
    (hθ_smul : ∀ q a, θ (CommQAlgOps.smul q a) = CommQAlgOps.smul q (θ a))
    (hθ_mul : ∀ a b, θ (CommQAlgOps.mul a b) = CommQAlgOps.add (CommQAlgOps.mul (θ a) b) (CommQAlgOps.mul a (θ b)))
    (E2 : R) (J : Nat → R)
    (hJ0 : CommQAlgOps.smul 8 (θ (J 0)) = CommQAlgOps.mul (CommQAlgOps.sub E2 CommQAlgOps.one) (J 0))
    (hJstep : ∀ m, J (m + 1) = CommQAlgOps.add (CommQAlgOps.smul 8 (θ (J m))) (J m)) :
    let c : Nat → R := Nat.rec CommQAlgOps.one (fun _ prev =>
      CommQAlgOps.add (CommQAlgOps.smul 8 (θ prev)) (CommQAlgOps.mul E2 prev))
    ∀ m : Nat, J m = CommQAlgOps.mul (c m) (J 0) := by
  have h8 : ofRatQ (8 : AllRFussCatalan.RatQ) = (8 : Rat) := ofRatQ_ofNat 8
  have h := AllRFussCatalan.Quasimodular.covariant_ladder_from_diff_alg (R := R) θ hθ_add
    (fun q a => hθ_smul (ofRatQ q) a) hθ_mul E2 J
    (by change CommQAlgOps.smul (ofRatQ 8) (θ (J 0)) = _; rw [h8]; exact hJ0)
    (fun m => by change J (m + 1) = CommQAlgOps.add (CommQAlgOps.smul (ofRatQ 8) (θ (J m))) (J m); rw [h8]; exact hJstep m)
  dsimp only at h ⊢
  intro m
  have hc : (Nat.rec CommQAlgOps.one (fun _ prev =>
      CommQAlgOps.add (CommQAlgOps.smul (ofRatQ 8) (θ prev)) (CommQAlgOps.mul E2 prev)) m : R) =
      Nat.rec CommQAlgOps.one (fun _ prev =>
        CommQAlgOps.add (CommQAlgOps.smul 8 (θ prev)) (CommQAlgOps.mul E2 prev)) m := by
    rw [h8]
  rw [← hc]
  exact h m

end GenericFPS

/-! ### Block 3: Embedding `QMod ↪ QPoly`, Truncation, `IsCommQAlg QPoly`, and Ramanujan `θ` -/

def qModToQPoly (p : AllRFussCatalan.Quasimodular.QMod) : QPoly :=
  fun m => ofRatQ (AllRFussCatalan.Quasimodular.QMod.coeff p m)

theorem ratSum_ofRatQ (n : Nat) (f : Nat → AllRFussCatalan.RatQ) :
    ofRatQ (@AllRFussCatalan.CommQAlg.finSum AllRFussCatalan.RatQ _ n f) =
      ratSum n (fun i => ofRatQ (f i)) := by
  induction n with
  | zero => exact ofRatQ_zero
  | succ k ih =>
    unfold AllRFussCatalan.CommQAlg.finSum ratSum
    change ofRatQ ((@AllRFussCatalan.CommQAlg.finSum AllRFussCatalan.RatQ _ k f) + f k) = _
    rw [ofRatQ_add, ih]

theorem ratSum_congr (n : Nat) (f g : Nat → Rat) (h : ∀ i, i < n → f i = g i) :
    ratSum n f = ratSum n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold ratSum
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem qModToQPoly_zero : qModToQPoly AllRFussCatalan.Quasimodular.QMod.zero = QPoly.zero := by
  funext m; exact ofRatQ_zero

theorem qModToQPoly_mono (m₀ : Mon) (c : AllRFussCatalan.RatQ) :
    qModToQPoly (AllRFussCatalan.Quasimodular.QMod.mono m₀ c) = QPoly.mono m₀ (ofRatQ c) := by
  funext m
  unfold qModToQPoly QPoly.mono
  rw [AllRFussCatalan.Quasimodular.QMod.coeff_mono]
  by_cases h : m = m₀
  · subst h; simp only [ite_true]
  · have h' : m₀ ≠ m := fun heq => h heq.symm
    simp only [h, h', ite_false, ofRatQ_zero]

theorem qModToQPoly_one : qModToQPoly AllRFussCatalan.Quasimodular.QMod.one = QPoly.one := by
  funext m
  unfold qModToQPoly QPoly.one QPoly.mono
  rw [AllRFussCatalan.Quasimodular.QMod.coeff_one]
  by_cases h : m = (0, 0, 0)
  · subst h; simp only [ite_true, ofRatQ_one]
  · have h' : (0, 0, 0) ≠ m := fun heq => h heq.symm
    simp only [h, h', ite_false, ofRatQ_zero]

theorem qModToQPoly_E2 : qModToQPoly AllRFussCatalan.Quasimodular.QMod.E2 = QPoly.E2 := qModToQPoly_mono (1, 0, 0) 1
theorem qModToQPoly_E4 : qModToQPoly AllRFussCatalan.Quasimodular.QMod.E4 = QPoly.E4 := qModToQPoly_mono (0, 1, 0) 1
theorem qModToQPoly_E6 : qModToQPoly AllRFussCatalan.Quasimodular.QMod.E6 = QPoly.E6 := qModToQPoly_mono (0, 0, 1) 1

theorem qModToQPoly_add (p q : AllRFussCatalan.Quasimodular.QMod) :
    qModToQPoly (AllRFussCatalan.Quasimodular.QMod.add p q) = QPoly.add (qModToQPoly p) (qModToQPoly q) := by
  funext m; unfold qModToQPoly QPoly.add
  rw [AllRFussCatalan.Quasimodular.QMod.coeff_add, ofRatQ_add]

theorem qModToQPoly_neg (p : AllRFussCatalan.Quasimodular.QMod) :
    qModToQPoly (AllRFussCatalan.Quasimodular.QMod.neg p) = QPoly.neg (qModToQPoly p) := by
  funext m; unfold qModToQPoly QPoly.neg
  rw [AllRFussCatalan.Quasimodular.QMod.coeff_neg, ofRatQ_neg]

theorem qModToQPoly_sub (p q : AllRFussCatalan.Quasimodular.QMod) :
    qModToQPoly (AllRFussCatalan.Quasimodular.QMod.sub p q) = QPoly.sub (qModToQPoly p) (qModToQPoly q) := by
  funext m
  change ofRatQ (AllRFussCatalan.Quasimodular.QMod.coeff (AllRFussCatalan.Quasimodular.QMod.add p (AllRFussCatalan.Quasimodular.QMod.neg q)) m) =
    qModToQPoly p m - qModToQPoly q m
  rw [AllRFussCatalan.Quasimodular.QMod.coeff_add, AllRFussCatalan.Quasimodular.QMod.coeff_neg, ofRatQ_add, ofRatQ_neg, ← Rat.sub_eq_add_neg]
  rfl

theorem qModToQPoly_smul (c : AllRFussCatalan.RatQ) (p : AllRFussCatalan.Quasimodular.QMod) :
    qModToQPoly (AllRFussCatalan.Quasimodular.QMod.smulQ c p) = QPoly.smul (ofRatQ c) (qModToQPoly p) := by
  funext m; unfold qModToQPoly QPoly.smul
  rw [AllRFussCatalan.Quasimodular.QMod.coeff_smulQ, ofRatQ_mul]

theorem qModToQPoly_mul (p q : AllRFussCatalan.Quasimodular.QMod) :
    qModToQPoly (AllRFussCatalan.Quasimodular.QMod.mul p q) = QPoly.mul (qModToQPoly p) (qModToQPoly q) := by
  funext m; unfold qModToQPoly QPoly.mul
  rw [AllRFussCatalan.Quasimodular.QMod.coeff_mul]
  unfold AllRFussCatalan.Quasimodular.tripleConv
  rw [ratSum_ofRatQ]
  apply ratSum_congr; intro a _
  rw [ratSum_ofRatQ]
  apply ratSum_congr; intro b _
  rw [ratSum_ofRatQ]
  apply ratSum_congr; intro c _
  exact ofRatQ_mul _ _

theorem qModToQPoly_finSum (n : Nat) (f : Nat → AllRFussCatalan.Quasimodular.QMod) :
    qModToQPoly (@AllRFussCatalan.CommQAlg.finSum AllRFussCatalan.Quasimodular.QMod _ n f) =
      CommQAlgOps.finSum n (fun i => qModToQPoly (f i)) := by
  induction n with
  | zero => exact qModToQPoly_zero
  | succ k ih =>
    change qModToQPoly (AllRFussCatalan.Quasimodular.QMod.add
      (@AllRFussCatalan.CommQAlg.finSum AllRFussCatalan.Quasimodular.QMod _ k f) (f k)) =
      QPoly.add (CommQAlgOps.finSum k (fun i => qModToQPoly (f i))) (qModToQPoly (f k))
    rw [qModToQPoly_add, ih]

theorem qModToQPoly_weightProj (w : Nat) (p : AllRFussCatalan.Quasimodular.QMod) :
    qModToQPoly (AllRFussCatalan.Quasimodular.QMod.weightProj w p) = QPoly.weightProj w (qModToQPoly p) := by
  funext m; unfold qModToQPoly QPoly.weightProj
  rw [AllRFussCatalan.Quasimodular.QMod.coeff_weightProj]
  change ofRatQ (if monWeight m = w then p.coeff m else 0) = if monWeight m = w then ofRatQ (p.coeff m) else 0
  split
  · rfl
  · exact ofRatQ_zero

theorem qModToQPoly_isHomog {w : Nat} {p : AllRFussCatalan.Quasimodular.QMod}
    (hp : AllRFussCatalan.Quasimodular.QMod.isHomog w p) : QPoly.isHomog w (qModToQPoly p) := by
  intro m hm
  apply hp m
  intro h0
  apply hm
  unfold qModToQPoly; rw [h0, ofRatQ_zero]

theorem qModToQPoly_isWeightLe {w : Nat} {p : AllRFussCatalan.Quasimodular.QMod}
    (hp : AllRFussCatalan.Quasimodular.QMod.isWeightLe w p) : QPoly.isWeightLe w (qModToQPoly p) := by
  intro m hm
  apply hp m
  intro h0
  apply hm
  unfold qModToQPoly; rw [h0, ofRatQ_zero]

/-! #### Exact Agreement of `QMod.theta` and `QPoly.theta` -/

theorem qpoly_theta_add (p q : QPoly) :
    QPoly.theta (QPoly.add p q) = QPoly.add (QPoly.theta p) (QPoly.theta q) := by
  funext ⟨a, b, c⟩
  unfold QPoly.theta QPoly.add
  dsimp only
  have h1 : (if a ≥ 1 then ((((a - 1 : Nat) : Rat) / 12) + ((b : Rat) / 3) + ((c : Rat) / 2)) * (p (a - 1, b, c) + q (a - 1, b, c)) else 0) =
      (if a ≥ 1 then ((((a - 1 : Nat) : Rat) / 12) + ((b : Rat) / 3) + ((c : Rat) / 2)) * p (a - 1, b, c) else 0) +
      (if a ≥ 1 then ((((a - 1 : Nat) : Rat) / 12) + ((b : Rat) / 3) + ((c : Rat) / 2)) * q (a - 1, b, c) else 0) := by
    split
    · exact Rat.mul_add _ _ _
    · exact (Rat.add_zero 0).symm
  have h2 : (if b ≥ 1 then -((((a + 1 : Nat) : Rat) / 12)) * (p (a + 1, b - 1, c) + q (a + 1, b - 1, c)) else 0) =
      (if b ≥ 1 then -((((a + 1 : Nat) : Rat) / 12)) * p (a + 1, b - 1, c) else 0) +
      (if b ≥ 1 then -((((a + 1 : Nat) : Rat) / 12)) * q (a + 1, b - 1, c) else 0) := by
    split
    · exact Rat.mul_add _ _ _
    · exact (Rat.add_zero 0).symm
  have h3 : (if c ≥ 1 then -((((b + 1 : Nat) : Rat) / 3)) * (p (a, b + 1, c - 1) + q (a, b + 1, c - 1)) else 0) =
      (if c ≥ 1 then -((((b + 1 : Nat) : Rat) / 3)) * p (a, b + 1, c - 1) else 0) +
      (if c ≥ 1 then -((((b + 1 : Nat) : Rat) / 3)) * q (a, b + 1, c - 1) else 0) := by
    split
    · exact Rat.mul_add _ _ _
    · exact (Rat.add_zero 0).symm
  have h4 : (if b ≥ 2 then -((((c + 1 : Nat) : Rat) / 2)) * (p (a, b - 2, c + 1) + q (a, b - 2, c + 1)) else 0) =
      (if b ≥ 2 then -((((c + 1 : Nat) : Rat) / 2)) * p (a, b - 2, c + 1) else 0) +
      (if b ≥ 2 then -((((c + 1 : Nat) : Rat) / 2)) * q (a, b - 2, c + 1) else 0) := by
    split
    · exact Rat.mul_add _ _ _
    · exact (Rat.add_zero 0).symm
  rw [h1, h2, h3, h4]
  have hswap : ∀ x₁ x₂ y₁ y₂ : Rat, (x₁ + x₂) + (y₁ + y₂) = (x₁ + y₁) + (x₂ + y₂) := fun x₁ x₂ y₁ y₂ => by
    rw [Rat.add_assoc, ← Rat.add_assoc x₂, Rat.add_comm x₂ y₁, Rat.add_assoc, Rat.add_assoc]
  have h4swap : ∀ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : Rat,
      (((a₁ + a₂) + (b₁ + b₂)) + (c₁ + c₂)) + (d₁ + d₂) =
        (((a₁ + b₁) + c₁) + d₁) + (((a₂ + b₂) + c₂) + d₂) := fun a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ => by
    rw [hswap a₁ a₂ b₁ b₂, hswap (a₁ + b₁) (a₂ + b₂) c₁ c₂,
      hswap ((a₁ + b₁) + c₁) ((a₂ + b₂) + c₂) d₁ d₂]
  exact h4swap _ _ _ _ _ _ _ _

theorem qpoly_theta_smul (k : Rat) (p : QPoly) :
    QPoly.theta (QPoly.smul k p) = QPoly.smul k (QPoly.theta p) := by
  funext ⟨a, b, c⟩
  unfold QPoly.theta QPoly.smul
  dsimp only
  have hmul : ∀ u v : Rat, u * (k * v) = k * (u * v) := fun u v => by
    rw [← Rat.mul_assoc, Rat.mul_comm u k, Rat.mul_assoc]
  have h1 : (if a ≥ 1 then ((((a - 1 : Nat) : Rat) / 12) + ((b : Rat) / 3) + ((c : Rat) / 2)) * (k * p (a - 1, b, c)) else 0) =
      k * (if a ≥ 1 then ((((a - 1 : Nat) : Rat) / 12) + ((b : Rat) / 3) + ((c : Rat) / 2)) * p (a - 1, b, c) else 0) := by
    split
    · exact hmul _ _
    · exact (Rat.mul_zero k).symm
  have h2 : (if b ≥ 1 then -((((a + 1 : Nat) : Rat) / 12)) * (k * p (a + 1, b - 1, c)) else 0) =
      k * (if b ≥ 1 then -((((a + 1 : Nat) : Rat) / 12)) * p (a + 1, b - 1, c) else 0) := by
    split
    · exact hmul _ _
    · exact (Rat.mul_zero k).symm
  have h3 : (if c ≥ 1 then -((((b + 1 : Nat) : Rat) / 3)) * (k * p (a, b + 1, c - 1)) else 0) =
      k * (if c ≥ 1 then -((((b + 1 : Nat) : Rat) / 3)) * p (a, b + 1, c - 1) else 0) := by
    split
    · exact hmul _ _
    · exact (Rat.mul_zero k).symm
  have h4 : (if b ≥ 2 then -((((c + 1 : Nat) : Rat) / 2)) * (k * p (a, b - 2, c + 1)) else 0) =
      k * (if b ≥ 2 then -((((c + 1 : Nat) : Rat) / 2)) * p (a, b - 2, c + 1) else 0) := by
    split
    · exact hmul _ _
    · exact (Rat.mul_zero k).symm
  rw [h1, h2, h3, h4, ← Rat.mul_add, ← Rat.mul_add, ← Rat.mul_add]

theorem qpoly_theta_zero : QPoly.theta QPoly.zero = QPoly.zero := by
  have h := qpoly_theta_smul 0 QPoly.zero
  have h0 : QPoly.smul 0 QPoly.zero = QPoly.zero := by
    funext m; exact Rat.zero_mul _
  rw [h0] at h; rw [h]; funext m; exact Rat.zero_mul _

theorem coeff_dE2_poly :
    qModToQPoly AllRFussCatalan.Quasimodular.QMod.dE2 =
      QPoly.smul ((1 : Rat) / 12) (QPoly.sub (QPoly.mono (2, 0, 0) 1) (QPoly.mono (0, 1, 0) 1)) := by
  have h : AllRFussCatalan.Quasimodular.QMod.dE2 =
      AllRFussCatalan.Quasimodular.QMod.smulQ (AllRFussCatalan.RatQ.ofFrac 1 12)
        (AllRFussCatalan.Quasimodular.QMod.sub (AllRFussCatalan.Quasimodular.QMod.mono (2, 0, 0) 1) (AllRFussCatalan.Quasimodular.QMod.mono (0, 1, 0) 1)) := by
    decide
  rw [h, qModToQPoly_smul, qModToQPoly_sub, qModToQPoly_mono, qModToQPoly_mono,
    ofRatQ_ofFrac 1 12 (Nat.succ_pos 11), ofRatQ_one]
  rfl

theorem coeff_dE4_poly :
    qModToQPoly AllRFussCatalan.Quasimodular.QMod.dE4 =
      QPoly.smul ((1 : Rat) / 3) (QPoly.sub (QPoly.mono (1, 1, 0) 1) (QPoly.mono (0, 0, 1) 1)) := by
  have h : AllRFussCatalan.Quasimodular.QMod.dE4 =
      AllRFussCatalan.Quasimodular.QMod.smulQ (AllRFussCatalan.RatQ.ofFrac 1 3)
        (AllRFussCatalan.Quasimodular.QMod.sub (AllRFussCatalan.Quasimodular.QMod.mono (1, 1, 0) 1) (AllRFussCatalan.Quasimodular.QMod.mono (0, 0, 1) 1)) := by
    decide
  rw [h, qModToQPoly_smul, qModToQPoly_sub, qModToQPoly_mono, qModToQPoly_mono,
    ofRatQ_ofFrac 1 3 (Nat.succ_pos 2), ofRatQ_one]
  rfl

theorem coeff_dE6_poly :
    qModToQPoly AllRFussCatalan.Quasimodular.QMod.dE6 =
      QPoly.smul ((1 : Rat) / 2) (QPoly.sub (QPoly.mono (1, 0, 1) 1) (QPoly.mono (0, 2, 0) 1)) := by
  have h : AllRFussCatalan.Quasimodular.QMod.dE6 =
      AllRFussCatalan.Quasimodular.QMod.smulQ (AllRFussCatalan.RatQ.ofFrac 1 2)
        (AllRFussCatalan.Quasimodular.QMod.sub (AllRFussCatalan.Quasimodular.QMod.mono (1, 0, 1) 1) (AllRFussCatalan.Quasimodular.QMod.mono (0, 2, 0) 1)) := by
    decide
  rw [h, qModToQPoly_smul, qModToQPoly_sub, qModToQPoly_mono, qModToQPoly_mono,
    ofRatQ_ofFrac 1 2 (Nat.succ_pos 1), ofRatQ_one]
  rfl

theorem qmod_mul_neg (a b : AllRFussCatalan.Quasimodular.QMod) :
    AllRFussCatalan.Quasimodular.QMod.mul a (AllRFussCatalan.Quasimodular.QMod.neg b) =
      AllRFussCatalan.Quasimodular.QMod.neg (AllRFussCatalan.Quasimodular.QMod.mul a b) :=
  @AllRFussCatalan.CommQAlg.mul_neg AllRFussCatalan.Quasimodular.QMod _ a b

theorem qModToQPoly_mul_mono_dE2 (a₀ b₀ c₀ : Nat) :
    qModToQPoly (AllRFussCatalan.Quasimodular.QMod.mul (AllRFussCatalan.Quasimodular.QMod.mono (a₀, b₀, c₀) 1) AllRFussCatalan.Quasimodular.QMod.dE2) =
      QPoly.smul ((1 : Rat) / 12)
        (QPoly.sub (QPoly.mono (a₀ + 2, b₀, c₀) 1) (QPoly.mono (a₀, b₀ + 1, c₀) 1)) := by
  have hd : AllRFussCatalan.Quasimodular.QMod.dE2 =
      AllRFussCatalan.Quasimodular.QMod.smulQ (AllRFussCatalan.RatQ.ofFrac 1 12)
        (AllRFussCatalan.Quasimodular.QMod.add (AllRFussCatalan.Quasimodular.QMod.mono (2, 0, 0) 1)
          (AllRFussCatalan.Quasimodular.QMod.neg (AllRFussCatalan.Quasimodular.QMod.mono (0, 1, 0) 1))) := by decide
  rw [hd, AllRFussCatalan.Quasimodular.QMod.smulQ_mul_right, AllRFussCatalan.Quasimodular.QMod.left_distrib,
    qmod_mul_neg, AllRFussCatalan.Quasimodular.QMod.mono_mul_mono, AllRFussCatalan.Quasimodular.QMod.mono_mul_mono]
  rw [qModToQPoly_smul, qModToQPoly_add, qModToQPoly_neg, qModToQPoly_mono, qModToQPoly_mono,
    ofRatQ_ofFrac 1 12 (Nat.succ_pos 11), ofRatQ_one]
  funext m
  change ((1 : Rat) / 12) * (QPoly.mono (a₀ + 2, b₀ + 0, c₀ + 0) 1 m + -(QPoly.mono (a₀ + 0, b₀ + 1, c₀ + 0) 1 m)) =
    ((1 : Rat) / 12) * (QPoly.mono (a₀ + 2, b₀, c₀) 1 m - QPoly.mono (a₀, b₀ + 1, c₀) 1 m)
  simp only [Nat.add_zero, Rat.sub_eq_add_neg]

theorem qModToQPoly_mul_mono_dE4 (a₀ b₀ c₀ : Nat) :
    qModToQPoly (AllRFussCatalan.Quasimodular.QMod.mul (AllRFussCatalan.Quasimodular.QMod.mono (a₀, b₀, c₀) 1) AllRFussCatalan.Quasimodular.QMod.dE4) =
      QPoly.smul ((1 : Rat) / 3)
        (QPoly.sub (QPoly.mono (a₀ + 1, b₀ + 1, c₀) 1) (QPoly.mono (a₀, b₀, c₀ + 1) 1)) := by
  have hd : AllRFussCatalan.Quasimodular.QMod.dE4 =
      AllRFussCatalan.Quasimodular.QMod.smulQ (AllRFussCatalan.RatQ.ofFrac 1 3)
        (AllRFussCatalan.Quasimodular.QMod.add (AllRFussCatalan.Quasimodular.QMod.mono (1, 1, 0) 1)
          (AllRFussCatalan.Quasimodular.QMod.neg (AllRFussCatalan.Quasimodular.QMod.mono (0, 0, 1) 1))) := by decide
  rw [hd, AllRFussCatalan.Quasimodular.QMod.smulQ_mul_right, AllRFussCatalan.Quasimodular.QMod.left_distrib,
    qmod_mul_neg, AllRFussCatalan.Quasimodular.QMod.mono_mul_mono, AllRFussCatalan.Quasimodular.QMod.mono_mul_mono]
  rw [qModToQPoly_smul, qModToQPoly_add, qModToQPoly_neg, qModToQPoly_mono, qModToQPoly_mono,
    ofRatQ_ofFrac 1 3 (Nat.succ_pos 2), ofRatQ_one]
  funext m
  change ((1 : Rat) / 3) * (QPoly.mono (a₀ + 1, b₀ + 1, c₀ + 0) 1 m + -(QPoly.mono (a₀ + 0, b₀ + 0, c₀ + 1) 1 m)) =
    ((1 : Rat) / 3) * (QPoly.mono (a₀ + 1, b₀ + 1, c₀) 1 m - QPoly.mono (a₀, b₀, c₀ + 1) 1 m)
  simp only [Nat.add_zero, Rat.sub_eq_add_neg]

theorem qModToQPoly_mul_mono_dE6 (a₀ b₀ c₀ : Nat) :
    qModToQPoly (AllRFussCatalan.Quasimodular.QMod.mul (AllRFussCatalan.Quasimodular.QMod.mono (a₀, b₀, c₀) 1) AllRFussCatalan.Quasimodular.QMod.dE6) =
      QPoly.smul ((1 : Rat) / 2)
        (QPoly.sub (QPoly.mono (a₀ + 1, b₀, c₀ + 1) 1) (QPoly.mono (a₀, b₀ + 2, c₀) 1)) := by
  have hd : AllRFussCatalan.Quasimodular.QMod.dE6 =
      AllRFussCatalan.Quasimodular.QMod.smulQ (AllRFussCatalan.RatQ.ofFrac 1 2)
        (AllRFussCatalan.Quasimodular.QMod.add (AllRFussCatalan.Quasimodular.QMod.mono (1, 0, 1) 1)
          (AllRFussCatalan.Quasimodular.QMod.neg (AllRFussCatalan.Quasimodular.QMod.mono (0, 2, 0) 1))) := by decide
  rw [hd, AllRFussCatalan.Quasimodular.QMod.smulQ_mul_right, AllRFussCatalan.Quasimodular.QMod.left_distrib,
    qmod_mul_neg, AllRFussCatalan.Quasimodular.QMod.mono_mul_mono, AllRFussCatalan.Quasimodular.QMod.mono_mul_mono]
  rw [qModToQPoly_smul, qModToQPoly_add, qModToQPoly_neg, qModToQPoly_mono, qModToQPoly_mono,
    ofRatQ_ofFrac 1 2 (Nat.succ_pos 1), ofRatQ_one]
  funext m
  change ((1 : Rat) / 2) * (QPoly.mono (a₀ + 1, b₀ + 0, c₀ + 1) 1 m + -(QPoly.mono (a₀ + 0, b₀ + 2, c₀ + 0) 1 m)) =
    ((1 : Rat) / 2) * (QPoly.mono (a₀ + 1, b₀, c₀ + 1) 1 m - QPoly.mono (a₀, b₀ + 2, c₀) 1 m)
  simp only [Nat.add_zero, Rat.sub_eq_add_neg]

theorem rat_nat_mul_one_div (n : Nat) (k : Rat) : (n : Rat) * ((1 : Rat) / k) = (n : Rat) / k := by
  rw [Rat.div_def, Rat.div_def, Rat.one_mul]

theorem qModToQPoly_thetaMono (m₀ : Mon) :
    qModToQPoly (AllRFussCatalan.Quasimodular.QMod.thetaMono m₀) = QPoly.theta (QPoly.mono m₀ 1) := by
  rcases m₀ with ⟨a₀, b₀, c₀⟩
  funext ⟨a, b, c⟩
  unfold AllRFussCatalan.Quasimodular.QMod.thetaMono
  dsimp only
  rw [qModToQPoly_add, qModToQPoly_add]
  unfold QPoly.add QPoly.theta
  dsimp only
  apply Eq.trans (b :=
    (((if a ≥ 1 then (((a - 1 : Nat) : Rat) / 12) * QPoly.mono (a₀, b₀, c₀) 1 (a - 1, b, c) else 0) +
      (if b ≥ 1 then -((((a + 1 : Nat) : Rat) / 12)) * QPoly.mono (a₀, b₀, c₀) 1 (a + 1, b - 1, c) else 0)) +
     ((if a ≥ 1 then ((b : Rat) / 3) * QPoly.mono (a₀, b₀, c₀) 1 (a - 1, b, c) else 0) +
      (if c ≥ 1 then -((((b + 1 : Nat) : Rat) / 3)) * QPoly.mono (a₀, b₀, c₀) 1 (a, b + 1, c - 1) else 0))) +
    ((if a ≥ 1 then ((c : Rat) / 2) * QPoly.mono (a₀, b₀, c₀) 1 (a - 1, b, c) else 0) +
     (if b ≥ 2 then -((((c + 1 : Nat) : Rat) / 2)) * QPoly.mono (a₀, b₀, c₀) 1 (a, b - 2, c + 1) else 0)))
  · congr 1
    · congr 1
      · cases a₀ with
        | zero =>
          rw [qModToQPoly_zero]
          change (0 : Rat) = _
          have ha1 : (if a ≥ 1 then (((a - 1 : Nat) : Rat) / 12) * QPoly.mono (0, b₀, c₀) 1 (a - 1, b, c) else 0) = 0 := by
            split
            · unfold QPoly.mono; split
              · rename_i hge h; have ha0 : a - 1 = 0 := congrArg Prod.fst h
                rw [ha0]; simp [Rat.div_def, Rat.zero_mul]
              · exact Rat.mul_zero _
            · rfl
          have hb1 : (if b ≥ 1 then -((((a + 1 : Nat) : Rat) / 12)) * QPoly.mono (0, b₀, c₀) 1 (a + 1, b - 1, c) else 0) = 0 := by
            split
            · unfold QPoly.mono; split
              · rename_i _ h; exact False.elim (Nat.succ_ne_zero a (congrArg Prod.fst h))
              · exact Rat.mul_zero _
            · rfl
          rw [ha1, hb1, Rat.add_zero]
        | succ a' =>
          rw [qModToQPoly_smul, ofRatQ_ofNat, qModToQPoly_mul_mono_dE2]
          unfold QPoly.smul QPoly.sub QPoly.mono
          have hlhs : ((a' + 1 : Nat) : Rat) * (((1 : Rat) / 12) *
              ((if (a, b, c) = (a' + 2, b₀, c₀) then (1 : Rat) else 0) -
               (if (a, b, c) = (a', b₀ + 1, c₀) then (1 : Rat) else 0))) =
              ((if (a, b, c) = (a' + 2, b₀, c₀) then (((a' + 1 : Nat) : Rat) / 12) else 0)) +
              ((if (a, b, c) = (a', b₀ + 1, c₀) then -((((a' + 1 : Nat) : Rat) / 12)) else 0)) := by
            rw [← Rat.mul_assoc, rat_nat_mul_one_div, Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg]
            congr 1
            · split
              · exact Rat.mul_one _
              · exact Rat.mul_zero _
            · split
              · rw [Rat.mul_one]
              · rw [Rat.mul_zero, Rat.neg_zero]
          rw [hlhs]
          congr 1
          · by_cases h : (a, b, c) = (a' + 2, b₀, c₀)
            · have ha : a = a' + 2 := congrArg Prod.fst h
              have hb : b = b₀ := congrArg (fun x => x.2.1) h
              have hc : c = c₀ := congrArg (fun x => x.2.2) h
              subst ha; subst hb; subst hc
              have hge : a' + 2 ≥ 1 := Nat.succ_le_succ (Nat.zero_le _)
              have hsub : a' + 2 - 1 = a' + 1 := rfl
              simp only [hge, hsub, ite_true, Rat.mul_one]
            · simp only [h, ite_false]
              split
              · rename_i hge
                split
                · rename_i h2
                  have ha : a - 1 = a' + 1 := congrArg Prod.fst h2
                  have hb : b = b₀ := congrArg (fun x => x.2.1) h2
                  have hc : c = c₀ := congrArg (fun x => x.2.2) h2
                  have ha' : a = a' + 2 := by omega
                  exact False.elim (h (by rw [ha', hb, hc]))
                · exact (Rat.mul_zero _).symm
              · rfl
          · by_cases h : (a, b, c) = (a', b₀ + 1, c₀)
            · have ha : a = a' := congrArg Prod.fst h
              have hb : b = b₀ + 1 := congrArg (fun x => x.2.1) h
              have hc : c = c₀ := congrArg (fun x => x.2.2) h
              subst ha; subst hb; subst hc
              have hge : b₀ + 1 ≥ 1 := Nat.succ_le_succ (Nat.zero_le _)
              simp only [hge, ite_true, Nat.add_sub_cancel, Rat.mul_one]
            · simp only [h, ite_false]
              split
              · rename_i hge
                split
                · rename_i h2
                  have ha : a + 1 = a' + 1 := congrArg Prod.fst h2
                  have hb : b - 1 = b₀ := congrArg (fun x => x.2.1) h2
                  have hc : c = c₀ := congrArg (fun x => x.2.2) h2
                  have ha' : a = a' := by omega
                  have hb' : b = b₀ + 1 := by omega
                  exact False.elim (h (by rw [ha', hb', hc]))
                · exact (Rat.mul_zero _).symm
              · rfl
      · cases b₀ with
        | zero =>
          rw [qModToQPoly_zero]
          change (0 : Rat) = _
          have ha1 : (if a ≥ 1 then ((b : Rat) / 3) * QPoly.mono (a₀, 0, c₀) 1 (a - 1, b, c) else 0) = 0 := by
            split
            · unfold QPoly.mono; split
              · rename_i _ h; have hb0 : b = 0 := congrArg (fun x => x.2.1) h
                rw [hb0]; simp [Rat.div_def, Rat.zero_mul]
              · exact Rat.mul_zero _
            · rfl
          have hc1 : (if c ≥ 1 then -((((b + 1 : Nat) : Rat) / 3)) * QPoly.mono (a₀, 0, c₀) 1 (a, b + 1, c - 1) else 0) = 0 := by
            split
            · unfold QPoly.mono; split
              · rename_i _ h; exact False.elim (Nat.succ_ne_zero b (congrArg (fun x => x.2.1) h))
              · exact Rat.mul_zero _
            · rfl
          rw [ha1, hc1, Rat.add_zero]
        | succ b' =>
          rw [qModToQPoly_smul, ofRatQ_ofNat, qModToQPoly_mul_mono_dE4]
          unfold QPoly.smul QPoly.sub QPoly.mono
          have hlhs : ((b' + 1 : Nat) : Rat) * (((1 : Rat) / 3) *
              ((if (a, b, c) = (a₀ + 1, b' + 1, c₀) then (1 : Rat) else 0) -
               (if (a, b, c) = (a₀, b', c₀ + 1) then (1 : Rat) else 0))) =
              ((if (a, b, c) = (a₀ + 1, b' + 1, c₀) then (((b' + 1 : Nat) : Rat) / 3) else 0)) +
              ((if (a, b, c) = (a₀, b', c₀ + 1) then -((((b' + 1 : Nat) : Rat) / 3)) else 0)) := by
            rw [← Rat.mul_assoc, rat_nat_mul_one_div, Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg]
            congr 1
            · split
              · exact Rat.mul_one _
              · exact Rat.mul_zero _
            · split
              · rw [Rat.mul_one]
              · rw [Rat.mul_zero, Rat.neg_zero]
          rw [hlhs]
          congr 1
          · by_cases h : (a, b, c) = (a₀ + 1, b' + 1, c₀)
            · have ha : a = a₀ + 1 := congrArg Prod.fst h
              have hb : b = b' + 1 := congrArg (fun x => x.2.1) h
              have hc : c = c₀ := congrArg (fun x => x.2.2) h
              subst ha; subst hb; subst hc
              have hge : a₀ + 1 ≥ 1 := Nat.succ_le_succ (Nat.zero_le _)
              simp only [hge, ite_true, Nat.add_sub_cancel, Rat.mul_one]
            · simp only [h, ite_false]
              split
              · rename_i hge
                split
                · rename_i h2
                  have ha : a - 1 = a₀ := congrArg Prod.fst h2
                  have hb : b = b' + 1 := congrArg (fun x => x.2.1) h2
                  have hc : c = c₀ := congrArg (fun x => x.2.2) h2
                  have ha' : a = a₀ + 1 := by omega
                  exact False.elim (h (by rw [ha', hb, hc]))
                · exact (Rat.mul_zero _).symm
              · rfl
          · by_cases h : (a, b, c) = (a₀, b', c₀ + 1)
            · have ha : a = a₀ := congrArg Prod.fst h
              have hb : b = b' := congrArg (fun x => x.2.1) h
              have hc : c = c₀ + 1 := congrArg (fun x => x.2.2) h
              subst ha; subst hb; subst hc
              have hge : c₀ + 1 ≥ 1 := Nat.succ_le_succ (Nat.zero_le _)
              simp only [hge, ite_true, Nat.add_sub_cancel, Rat.mul_one]
            · simp only [h, ite_false]
              split
              · rename_i hge
                split
                · rename_i h2
                  have ha : a = a₀ := congrArg Prod.fst h2
                  have hb : b + 1 = b' + 1 := congrArg (fun x => x.2.1) h2
                  have hc : c - 1 = c₀ := congrArg (fun x => x.2.2) h2
                  have hb' : b = b' := by omega
                  have hc' : c = c₀ + 1 := by omega
                  exact False.elim (h (by rw [ha, hb', hc']))
                · exact (Rat.mul_zero _).symm
              · rfl
    · cases c₀ with
      | zero =>
        rw [qModToQPoly_zero]
        change (0 : Rat) = _
        have ha1 : (if a ≥ 1 then ((c : Rat) / 2) * QPoly.mono (a₀, b₀, 0) 1 (a - 1, b, c) else 0) = 0 := by
          split
          · unfold QPoly.mono; split
            · rename_i _ h; have hc0 : c = 0 := congrArg (fun x => x.2.2) h
              rw [hc0]; simp [Rat.div_def, Rat.zero_mul]
            · exact Rat.mul_zero _
          · rfl
        have hb2 : (if b ≥ 2 then -((((c + 1 : Nat) : Rat) / 2)) * QPoly.mono (a₀, b₀, 0) 1 (a, b - 2, c + 1) else 0) = 0 := by
          split
          · unfold QPoly.mono; split
            · rename_i _ h; exact False.elim (Nat.succ_ne_zero c (congrArg (fun x => x.2.2) h))
            · exact Rat.mul_zero _
          · rfl
        rw [ha1, hb2, Rat.add_zero]
      | succ c' =>
        rw [qModToQPoly_smul, ofRatQ_ofNat, qModToQPoly_mul_mono_dE6]
        unfold QPoly.smul QPoly.sub QPoly.mono
        have hlhs : ((c' + 1 : Nat) : Rat) * (((1 : Rat) / 2) *
            ((if (a, b, c) = (a₀ + 1, b₀, c' + 1) then (1 : Rat) else 0) -
             (if (a, b, c) = (a₀, b₀ + 2, c') then (1 : Rat) else 0))) =
            ((if (a, b, c) = (a₀ + 1, b₀, c' + 1) then (((c' + 1 : Nat) : Rat) / 2) else 0)) +
            ((if (a, b, c) = (a₀, b₀ + 2, c') then -((((c' + 1 : Nat) : Rat) / 2)) else 0)) := by
          rw [← Rat.mul_assoc, rat_nat_mul_one_div, Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg]
          congr 1
          · split
            · exact Rat.mul_one _
            · exact Rat.mul_zero _
          · split
            · rw [Rat.mul_one]
            · rw [Rat.mul_zero, Rat.neg_zero]
        rw [hlhs]
        congr 1
        · by_cases h : (a, b, c) = (a₀ + 1, b₀, c' + 1)
          · have ha : a = a₀ + 1 := congrArg Prod.fst h
            have hb : b = b₀ := congrArg (fun x => x.2.1) h
            have hc : c = c' + 1 := congrArg (fun x => x.2.2) h
            subst ha; subst hb; subst hc
            have hge : a₀ + 1 ≥ 1 := Nat.succ_le_succ (Nat.zero_le _)
            simp only [hge, ite_true, Nat.add_sub_cancel, Rat.mul_one]
          · simp only [h, ite_false]
            split
            · rename_i hge
              split
              · rename_i h2
                have ha : a - 1 = a₀ := congrArg Prod.fst h2
                have hb : b = b₀ := congrArg (fun x => x.2.1) h2
                have hc : c = c' + 1 := congrArg (fun x => x.2.2) h2
                have ha' : a = a₀ + 1 := by omega
                exact False.elim (h (by rw [ha', hb, hc]))
              · exact (Rat.mul_zero _).symm
            · rfl
        · by_cases h : (a, b, c) = (a₀, b₀ + 2, c')
          · have ha : a = a₀ := congrArg Prod.fst h
            have hb : b = b₀ + 2 := congrArg (fun x => x.2.1) h
            have hc : c = c' := congrArg (fun x => x.2.2) h
            subst ha; subst hb; subst hc
            have hge : b₀ + 2 ≥ 2 := Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))
            simp only [hge, ite_true, Nat.add_sub_cancel, Rat.mul_one]
          · simp only [h, ite_false]
            split
            · rename_i hge
              split
              · rename_i h2
                have ha : a = a₀ := congrArg Prod.fst h2
                have hb : b - 2 = b₀ := congrArg (fun x => x.2.1) h2
                have hc : c + 1 = c' + 1 := congrArg (fun x => x.2.2) h2
                have hb' : b = b₀ + 2 := by omega
                have hc' : c = c' := by omega
                exact False.elim (h (by rw [ha, hb', hc']))
              · exact (Rat.mul_zero _).symm
            · rfl
  · have hcomb : (if a ≥ 1 then ((((a - 1 : Nat) : Rat) / 12) + ((b : Rat) / 3) + ((c : Rat) / 2)) *
          QPoly.mono (a₀, b₀, c₀) 1 (a - 1, b, c) else 0) =
        (if a ≥ 1 then (((a - 1 : Nat) : Rat) / 12) * QPoly.mono (a₀, b₀, c₀) 1 (a - 1, b, c) else 0) +
        (if a ≥ 1 then ((b : Rat) / 3) * QPoly.mono (a₀, b₀, c₀) 1 (a - 1, b, c) else 0) +
        (if a ≥ 1 then ((c : Rat) / 2) * QPoly.mono (a₀, b₀, c₀) 1 (a - 1, b, c) else 0) := by
      split
      · rw [Rat.add_mul, Rat.add_mul]
      · rw [Rat.add_zero, Rat.add_zero]
    rw [hcomb]
    have hr : ∀ x₁ y₁ x₂ y₂ x₃ y₃ : Rat,
        ((x₁ + y₁) + (x₂ + y₂)) + (x₃ + y₃) = (((x₁ + x₂ + x₃) + y₁) + y₂) + y₃ := fun x₁ y₁ x₂ y₂ x₃ y₃ => by
      have h1 : (x₁ + y₁) + (x₂ + y₂) = ((x₁ + x₂) + y₁) + y₂ := by
        rw [Rat.add_assoc, ← Rat.add_assoc y₁, Rat.add_comm y₁ x₂, Rat.add_assoc, ← Rat.add_assoc, ← Rat.add_assoc]
      rw [h1, ← Rat.add_assoc]
      congr 1
      rw [Rat.add_assoc (x₁ + x₂) y₁ y₂, Rat.add_assoc (x₁ + x₂), Rat.add_comm (y₁ + y₂) x₃,
        ← Rat.add_assoc (x₁ + x₂) x₃, ← Rat.add_assoc]
    exact hr _ _ _ _ _ _

theorem qModToQPoly_thetaList (l : List (Mon × AllRFussCatalan.RatQ)) :
    qModToQPoly (AllRFussCatalan.Quasimodular.QMod.thetaList l) =
      QPoly.theta (fun m => ofRatQ (AllRFussCatalan.Quasimodular.coeffList l m)) := by
  induction l with
  | nil =>
    change qModToQPoly AllRFussCatalan.Quasimodular.QMod.zero = QPoly.theta (fun _ => ofRatQ 0)
    rw [qModToQPoly_zero]
    have h0 : (fun _ : Mon => ofRatQ 0) = QPoly.zero := by funext _; exact ofRatQ_zero
    rw [h0, qpoly_theta_zero]
  | cons hd rest ih =>
    rcases hd with ⟨m₀, c₀⟩
    unfold AllRFussCatalan.Quasimodular.QMod.thetaList
    rw [qModToQPoly_add, qModToQPoly_smul, qModToQPoly_thetaMono, ih,
      ← qpoly_theta_smul, ← qpoly_theta_add]
    congr 1
    funext m
    change (ofRatQ c₀ * if m = m₀ then 1 else 0) + ofRatQ (AllRFussCatalan.Quasimodular.coeffList rest m) =
      ofRatQ (if m₀ = m then c₀ + AllRFussCatalan.Quasimodular.coeffList rest m
        else AllRFussCatalan.Quasimodular.coeffList rest m)
    by_cases h : m = m₀
    · subst h
      simp only [ite_true, Rat.mul_one, ofRatQ_add]
    · have h' : m₀ ≠ m := fun heq => h heq.symm
      simp only [h, h', ite_false, Rat.mul_zero, Rat.zero_add]

theorem qModToQPoly_theta (p : AllRFussCatalan.Quasimodular.QMod) :
    qModToQPoly (AllRFussCatalan.Quasimodular.QMod.theta p) = QPoly.theta (qModToQPoly p) :=
  qModToQPoly_thetaList p.terms

/-! #### Finite Truncation `QPoly → QMod` to Lift `QMod` Ring & Derivation Laws to All of `QPoly` -/

def truncQMod (A B C : Nat) (p : QPoly) : AllRFussCatalan.Quasimodular.QMod :=
  @AllRFussCatalan.CommQAlg.finSum AllRFussCatalan.Quasimodular.QMod _ (A + 1) (fun a =>
    @AllRFussCatalan.CommQAlg.finSum AllRFussCatalan.Quasimodular.QMod _ (B + 1) (fun b =>
      @AllRFussCatalan.CommQAlg.finSum AllRFussCatalan.Quasimodular.QMod _ (C + 1) (fun c =>
        AllRFussCatalan.Quasimodular.QMod.mono (a, b, c) (toRatQ (p (a, b, c))))))

theorem qModToQPoly_truncQMod_eq (A B C : Nat) (p : QPoly) (a b c : Nat)
    (ha : a ≤ A) (hb : b ≤ B) (hc : c ≤ C) :
    qModToQPoly (truncQMod A B C p) (a, b, c) = p (a, b, c) := by
  have h1 : ∀ n (f : Nat → AllRFussCatalan.Quasimodular.QMod) (m : Mon),
      qModToQPoly (@AllRFussCatalan.CommQAlg.finSum AllRFussCatalan.Quasimodular.QMod _ n f) m =
      ratSum n (fun i => qModToQPoly (f i) m) := fun n f m => by
    induction n with
    | zero => exact congrFun qModToQPoly_zero m
    | succ k ih =>
      change qModToQPoly (AllRFussCatalan.Quasimodular.QMod.add
        (@AllRFussCatalan.CommQAlg.finSum AllRFussCatalan.Quasimodular.QMod _ k f) (f k)) m = _
      rw [qModToQPoly_add]; exact congrArg (fun x => x + qModToQPoly (f k) m) ih
  have hsingle : ∀ n (f : Nat → Rat) (k : Nat), k < n →
      (∀ i, i < n → i ≠ k → f i = 0) → ratSum n f = f k := fun n f k hk h0 => by
    induction n with
    | zero => exact False.elim (Nat.not_lt_zero k hk)
    | succ m ih =>
      unfold ratSum
      by_cases hkm : k = m
      · subst hkm
        have hz : ratSum k f = 0 := by
          have : ∀ j, j ≤ k → ratSum j f = 0 := fun j => by
            induction j with
            | zero => intro _; rfl
            | succ l ihl =>
              intro hl
              unfold ratSum
              rw [ihl (Nat.le_of_succ_le hl),
                h0 l (Nat.lt_succ_of_lt hl) (Nat.ne_of_lt hl), Rat.add_zero]
          exact this k (Nat.le_refl k)
        rw [hz, Rat.zero_add]
      · have hklt : k < m := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) hkm
        rw [ih hklt (fun i hi hne => h0 i (Nat.lt_succ_of_lt hi) hne),
          h0 m (Nat.lt_succ_self m) (fun heq => hkm heq.symm), Rat.add_zero]
  unfold truncQMod
  rw [h1]
  rw [hsingle (A + 1) _ a (Nat.lt_succ_of_le ha)]
  · rw [h1]
    rw [hsingle (B + 1) _ b (Nat.lt_succ_of_le hb)]
    · rw [h1]
      rw [hsingle (C + 1) _ c (Nat.lt_succ_of_le hc)]
      · rw [qModToQPoly_mono]; unfold QPoly.mono; simp only [ite_true, ofRatQ_toRatQ]
      · intro i _ hne; rw [qModToQPoly_mono]; unfold QPoly.mono
        have hne' : (a, b, c) ≠ (a, b, i) := fun h => hne (congrArg (fun x => x.2.2) h).symm
        simp only [hne', ite_false]
    · intro i _ hne; rw [h1]
      have hz : ∀ n (g : Nat → Rat), (∀ j, j < n → g j = 0) → ratSum n g = 0 := fun n g hg => by
        induction n with
        | zero => rfl
        | succ k ih => unfold ratSum; rw [ih (fun j hj => hg j (Nat.lt_succ_of_lt hj)), hg k (Nat.lt_succ_self k), Rat.add_zero]
      apply hz; intro j _
      rw [qModToQPoly_mono]; unfold QPoly.mono
      have hne' : (a, b, c) ≠ (a, i, j) := fun h => hne (congrArg (fun x => x.2.1) h).symm
      simp only [hne', ite_false]
  · intro i _ hne; rw [h1]
    have hz : ∀ n (g : Nat → Rat), (∀ j, j < n → g j = 0) → ratSum n g = 0 := fun n g hg => by
      induction n with
      | zero => rfl
      | succ k ih => unfold ratSum; rw [ih (fun j hj => hg j (Nat.lt_succ_of_lt hj)), hg k (Nat.lt_succ_self k), Rat.add_zero]
    apply hz; intro j _
    rw [h1]; apply hz; intro k _
    rw [qModToQPoly_mono]; unfold QPoly.mono
    have hne' : (a, b, c) ≠ (i, j, k) := fun h => hne (congrArg Prod.fst h).symm
    simp only [hne', ite_false]

theorem qpoly_mul_congr_at (p₁ p₂ q₁ q₂ : QPoly) (a b c : Nat)
    (hp : ∀ x y z, x ≤ a → y ≤ b → z ≤ c → p₁ (x, y, z) = p₂ (x, y, z))
    (hq : ∀ x y z, x ≤ a → y ≤ b → z ≤ c → q₁ (x, y, z) = q₂ (x, y, z)) :
    QPoly.mul p₁ q₁ (a, b, c) = QPoly.mul p₂ q₂ (a, b, c) := by
  unfold QPoly.mul; dsimp only
  apply ratSum_congr; intro i hi
  apply ratSum_congr; intro j hj
  apply ratSum_congr; intro k hk
  rw [hp i j k (Nat.le_of_lt_succ hi) (Nat.le_of_lt_succ hj) (Nat.le_of_lt_succ hk),
    hq (a - i) (b - j) (c - k) (Nat.sub_le a i) (Nat.sub_le b j) (Nat.sub_le c k)]

theorem qpoly_theta_congr_at (p₁ p₂ : QPoly) (a b c : Nat)
    (hp : ∀ x y z, x ≤ a + 1 → y ≤ b + 1 → z ≤ c + 1 → p₁ (x, y, z) = p₂ (x, y, z)) :
    QPoly.theta p₁ (a, b, c) = QPoly.theta p₂ (a, b, c) := by
  unfold QPoly.theta; dsimp only
  rw [hp (a - 1) b c (Nat.le_trans (Nat.sub_le a 1) (Nat.le_succ a)) (Nat.le_succ b) (Nat.le_succ c),
    hp (a + 1) (b - 1) c (Nat.le_refl _) (Nat.le_trans (Nat.sub_le b 1) (Nat.le_succ b)) (Nat.le_succ c),
    hp a (b + 1) (c - 1) (Nat.le_succ a) (Nat.le_refl _) (Nat.le_trans (Nat.sub_le c 1) (Nat.le_succ c)),
    hp a (b - 2) (c + 1) (Nat.le_succ a) (Nat.le_trans (Nat.sub_le b 2) (Nat.le_succ b)) (Nat.le_refl _)]

theorem qpoly_isCommQAlg : IsCommQAlg QPoly where
  add_assoc p q r := by funext m; exact Rat.add_assoc (p m) (q m) (r m)
  add_comm p q := by funext m; exact Rat.add_comm (p m) (q m)
  zero_add p := by funext m; exact Rat.zero_add (p m)
  add_neg p := by funext m; exact Rat.add_neg_cancel (p m)
  mul_assoc p q r := by
    funext ⟨a, b, c⟩
    let p' := truncQMod a b c p
    let q' := truncQMod a b c q
    let r' := truncQMod a b c r
    have hp : ∀ x y z, x ≤ a → y ≤ b → z ≤ c → p (x, y, z) = qModToQPoly p' (x, y, z) :=
      fun x y z hx hy hz => (qModToQPoly_truncQMod_eq a b c p x y z hx hy hz).symm
    have hq : ∀ x y z, x ≤ a → y ≤ b → z ≤ c → q (x, y, z) = qModToQPoly q' (x, y, z) :=
      fun x y z hx hy hz => (qModToQPoly_truncQMod_eq a b c q x y z hx hy hz).symm
    have hr : ∀ x y z, x ≤ a → y ≤ b → z ≤ c → r (x, y, z) = qModToQPoly r' (x, y, z) :=
      fun x y z hx hy hz => (qModToQPoly_truncQMod_eq a b c r x y z hx hy hz).symm
    have hpq : ∀ x y z, x ≤ a → y ≤ b → z ≤ c →
        QPoly.mul p q (x, y, z) = QPoly.mul (qModToQPoly p') (qModToQPoly q') (x, y, z) :=
      fun x y z hx hy hz => qpoly_mul_congr_at p _ q _ x y z
        (fun i j k hi hj hk => hp i j k (Nat.le_trans hi hx) (Nat.le_trans hj hy) (Nat.le_trans hk hz))
        (fun i j k hi hj hk => hq i j k (Nat.le_trans hi hx) (Nat.le_trans hj hy) (Nat.le_trans hk hz))
    have hqr : ∀ x y z, x ≤ a → y ≤ b → z ≤ c →
        QPoly.mul q r (x, y, z) = QPoly.mul (qModToQPoly q') (qModToQPoly r') (x, y, z) :=
      fun x y z hx hy hz => qpoly_mul_congr_at q _ r _ x y z
        (fun i j k hi hj hk => hq i j k (Nat.le_trans hi hx) (Nat.le_trans hj hy) (Nat.le_trans hk hz))
        (fun i j k hi hj hk => hr i j k (Nat.le_trans hi hx) (Nat.le_trans hj hy) (Nat.le_trans hk hz))
    change QPoly.mul (QPoly.mul p q) r (a, b, c) = QPoly.mul p (QPoly.mul q r) (a, b, c)
    rw [qpoly_mul_congr_at _ _ _ _ a b c hpq hr, qpoly_mul_congr_at _ _ _ _ a b c hp hqr]
    rw [← qModToQPoly_mul, ← qModToQPoly_mul, ← qModToQPoly_mul, ← qModToQPoly_mul,
      AllRFussCatalan.Quasimodular.QMod.mul_assoc]
  mul_comm p q := by
    funext ⟨a, b, c⟩
    let p' := truncQMod a b c p
    let q' := truncQMod a b c q
    have hp : ∀ x y z, x ≤ a → y ≤ b → z ≤ c → p (x, y, z) = qModToQPoly p' (x, y, z) :=
      fun x y z hx hy hz => (qModToQPoly_truncQMod_eq a b c p x y z hx hy hz).symm
    have hq : ∀ x y z, x ≤ a → y ≤ b → z ≤ c → q (x, y, z) = qModToQPoly q' (x, y, z) :=
      fun x y z hx hy hz => (qModToQPoly_truncQMod_eq a b c q x y z hx hy hz).symm
    change QPoly.mul p q (a, b, c) = QPoly.mul q p (a, b, c)
    rw [qpoly_mul_congr_at _ _ _ _ a b c hp hq, qpoly_mul_congr_at _ _ _ _ a b c hq hp,
      ← qModToQPoly_mul, ← qModToQPoly_mul, AllRFussCatalan.Quasimodular.QMod.mul_comm]
  one_mul p := by
    funext ⟨a, b, c⟩
    let p' := truncQMod a b c p
    have hp : ∀ x y z, x ≤ a → y ≤ b → z ≤ c → p (x, y, z) = qModToQPoly p' (x, y, z) :=
      fun x y z hx hy hz => (qModToQPoly_truncQMod_eq a b c p x y z hx hy hz).symm
    change QPoly.mul QPoly.one p (a, b, c) = p (a, b, c)
    rw [← qModToQPoly_one, qpoly_mul_congr_at _ _ _ _ a b c (fun _ _ _ _ _ _ => rfl) hp,
      ← qModToQPoly_mul, AllRFussCatalan.Quasimodular.QMod.one_mul, ← hp a b c (Nat.le_refl a) (Nat.le_refl b) (Nat.le_refl c)]
  left_distrib p q r := by
    funext ⟨a, b, c⟩
    let p' := truncQMod a b c p
    let q' := truncQMod a b c q
    let r' := truncQMod a b c r
    have hp : ∀ x y z, x ≤ a → y ≤ b → z ≤ c → p (x, y, z) = qModToQPoly p' (x, y, z) :=
      fun x y z hx hy hz => (qModToQPoly_truncQMod_eq a b c p x y z hx hy hz).symm
    have hq : ∀ x y z, x ≤ a → y ≤ b → z ≤ c → q (x, y, z) = qModToQPoly q' (x, y, z) :=
      fun x y z hx hy hz => (qModToQPoly_truncQMod_eq a b c q x y z hx hy hz).symm
    have hr : ∀ x y z, x ≤ a → y ≤ b → z ≤ c → r (x, y, z) = qModToQPoly r' (x, y, z) :=
      fun x y z hx hy hz => (qModToQPoly_truncQMod_eq a b c r x y z hx hy hz).symm
    have hqr : ∀ x y z, x ≤ a → y ≤ b → z ≤ c →
        QPoly.add q r (x, y, z) = QPoly.add (qModToQPoly q') (qModToQPoly r') (x, y, z) :=
      fun x y z hx hy hz => by unfold QPoly.add; rw [hq x y z hx hy hz, hr x y z hx hy hz]
    change QPoly.mul p (QPoly.add q r) (a, b, c) = QPoly.add (QPoly.mul p q) (QPoly.mul p r) (a, b, c)
    rw [qpoly_mul_congr_at _ _ _ _ a b c hp hqr]
    unfold QPoly.add
    rw [qpoly_mul_congr_at _ _ _ _ a b c hp hq, qpoly_mul_congr_at _ _ _ _ a b c hp hr]
    change QPoly.mul (qModToQPoly p') (QPoly.add (qModToQPoly q') (qModToQPoly r')) (a, b, c) =
      QPoly.add (QPoly.mul (qModToQPoly p') (qModToQPoly q')) (QPoly.mul (qModToQPoly p') (qModToQPoly r')) (a, b, c)
    rw [← qModToQPoly_add, ← qModToQPoly_mul, ← qModToQPoly_mul, ← qModToQPoly_mul, ← qModToQPoly_add,
      AllRFussCatalan.Quasimodular.QMod.left_distrib]
  one_smul p := by funext m; exact Rat.one_mul (p m)
  zero_smul p := by funext m; exact Rat.zero_mul (p m)
  smul_add q p₁ p₂ := by funext m; exact Rat.mul_add q (p₁ m) (p₂ m)
  add_smul c₁ c₂ p := by funext m; exact Rat.add_mul c₁ c₂ (p m)
  mul_smul c₁ c₂ p := by funext m; exact Rat.mul_assoc c₁ c₂ (p m)
  smul_mul_left k p q := by
    funext ⟨a, b, c⟩
    let p' := truncQMod a b c p
    let q' := truncQMod a b c q
    have hp : ∀ x y z, x ≤ a → y ≤ b → z ≤ c → p (x, y, z) = qModToQPoly p' (x, y, z) :=
      fun x y z hx hy hz => (qModToQPoly_truncQMod_eq a b c p x y z hx hy hz).symm
    have hq : ∀ x y z, x ≤ a → y ≤ b → z ≤ c → q (x, y, z) = qModToQPoly q' (x, y, z) :=
      fun x y z hx hy hz => (qModToQPoly_truncQMod_eq a b c q x y z hx hy hz).symm
    have hkp : ∀ x y z, x ≤ a → y ≤ b → z ≤ c →
        QPoly.smul k p (x, y, z) = QPoly.smul (ofRatQ (toRatQ k)) (qModToQPoly p') (x, y, z) :=
      fun x y z hx hy hz => by unfold QPoly.smul; rw [ofRatQ_toRatQ, hp x y z hx hy hz]
    change QPoly.mul (QPoly.smul k p) q (a, b, c) = k * QPoly.mul p q (a, b, c)
    rw [qpoly_mul_congr_at _ _ _ _ a b c hkp hq, qpoly_mul_congr_at _ _ _ _ a b c hp hq]
    have hEq : QPoly.mul (QPoly.smul (ofRatQ (toRatQ k)) (qModToQPoly p')) (qModToQPoly q') (a, b, c) =
        QPoly.smul (ofRatQ (toRatQ k)) (QPoly.mul (qModToQPoly p') (qModToQPoly q')) (a, b, c) := by
      rw [← qModToQPoly_smul, ← qModToQPoly_mul, ← qModToQPoly_mul, ← qModToQPoly_smul,
        AllRFussCatalan.Quasimodular.QMod.smulQ_mul_left]
    rw [hEq]; unfold QPoly.smul; rw [ofRatQ_toRatQ]

local instance : IsCommQAlg QPoly := qpoly_isCommQAlg

theorem qpoly_theta_mul (p q : QPoly) :
    QPoly.theta (QPoly.mul p q) = QPoly.add (QPoly.mul (QPoly.theta p) q) (QPoly.mul p (QPoly.theta q)) := by
  funext ⟨a, b, c⟩
  let p' := truncQMod (a + 1) (b + 1) (c + 1) p
  let q' := truncQMod (a + 1) (b + 1) (c + 1) q
  have hp : ∀ x y z, x ≤ a + 1 → y ≤ b + 1 → z ≤ c + 1 → p (x, y, z) = qModToQPoly p' (x, y, z) :=
    fun x y z hx hy hz => (qModToQPoly_truncQMod_eq (a + 1) (b + 1) (c + 1) p x y z hx hy hz).symm
  have hq : ∀ x y z, x ≤ a + 1 → y ≤ b + 1 → z ≤ c + 1 → q (x, y, z) = qModToQPoly q' (x, y, z) :=
    fun x y z hx hy hz => (qModToQPoly_truncQMod_eq (a + 1) (b + 1) (c + 1) q x y z hx hy hz).symm
  have hpq : ∀ x y z, x ≤ a + 1 → y ≤ b + 1 → z ≤ c + 1 →
      QPoly.mul p q (x, y, z) = QPoly.mul (qModToQPoly p') (qModToQPoly q') (x, y, z) :=
    fun x y z hx hy hz => qpoly_mul_congr_at p _ q _ x y z
      (fun i j k hi hj hk => hp i j k (Nat.le_trans hi hx) (Nat.le_trans hj hy) (Nat.le_trans hk hz))
      (fun i j k hi hj hk => hq i j k (Nat.le_trans hi hx) (Nat.le_trans hj hy) (Nat.le_trans hk hz))
  have htp : ∀ x y z, x ≤ a → y ≤ b → z ≤ c →
      QPoly.theta p (x, y, z) = QPoly.theta (qModToQPoly p') (x, y, z) :=
    fun x y z hx hy hz => qpoly_theta_congr_at p _ x y z
      (fun i j k hi hj hk => hp i j k (Nat.le_trans hi (Nat.succ_le_succ hx))
        (Nat.le_trans hj (Nat.succ_le_succ hy)) (Nat.le_trans hk (Nat.succ_le_succ hz)))
  have htq : ∀ x y z, x ≤ a → y ≤ b → z ≤ c →
      QPoly.theta q (x, y, z) = QPoly.theta (qModToQPoly q') (x, y, z) :=
    fun x y z hx hy hz => qpoly_theta_congr_at q _ x y z
      (fun i j k hi hj hk => hq i j k (Nat.le_trans hi (Nat.succ_le_succ hx))
        (Nat.le_trans hj (Nat.succ_le_succ hy)) (Nat.le_trans hk (Nat.succ_le_succ hz)))
  rw [qpoly_theta_congr_at _ _ a b c hpq]
  unfold QPoly.add
  rw [qpoly_mul_congr_at _ _ _ _ a b c htp (fun x y z hx hy hz => hq x y z (Nat.le_succ_of_le hx) (Nat.le_succ_of_le hy) (Nat.le_succ_of_le hz)),
    qpoly_mul_congr_at _ _ _ _ a b c (fun x y z hx hy hz => hp x y z (Nat.le_succ_of_le hx) (Nat.le_succ_of_le hy) (Nat.le_succ_of_le hz)) htq]
  change QPoly.theta (QPoly.mul (qModToQPoly p') (qModToQPoly q')) (a, b, c) =
    QPoly.add (QPoly.mul (QPoly.theta (qModToQPoly p')) (qModToQPoly q'))
      (QPoly.mul (qModToQPoly p') (QPoly.theta (qModToQPoly q'))) (a, b, c)
  rw [← qModToQPoly_mul, ← qModToQPoly_theta, ← qModToQPoly_theta, ← qModToQPoly_theta,
    ← qModToQPoly_mul, ← qModToQPoly_mul, ← qModToQPoly_add, AllRFussCatalan.Quasimodular.QMod.theta_mul]

theorem qpoly_commQAlg_and_ramanujan_derivation_proof :
    IsCommQAlg QPoly ∧
    (∀ p q : QPoly, QPoly.theta (QPoly.add p q) = QPoly.add (QPoly.theta p) (QPoly.theta q)) ∧
    (∀ c : Rat, ∀ p : QPoly, QPoly.theta (QPoly.smul c p) = QPoly.smul c (QPoly.theta p)) ∧
    (∀ p q : QPoly, QPoly.theta (QPoly.mul p q) = QPoly.add (QPoly.mul (QPoly.theta p) q) (QPoly.mul p (QPoly.theta q))) ∧
    (QPoly.theta QPoly.E2 = QPoly.smul ((1 : Rat) / 12) (QPoly.sub (QPoly.mul QPoly.E2 QPoly.E2) QPoly.E4)) ∧
    (QPoly.theta QPoly.E4 = QPoly.smul ((1 : Rat) / 3) (QPoly.sub (QPoly.mul QPoly.E2 QPoly.E4) QPoly.E6)) ∧
    (QPoly.theta QPoly.E6 = QPoly.smul ((1 : Rat) / 2) (QPoly.sub (QPoly.mul QPoly.E2 QPoly.E6) (QPoly.mul QPoly.E4 QPoly.E4))) := by
  refine ⟨qpoly_isCommQAlg, qpoly_theta_add, qpoly_theta_smul, qpoly_theta_mul, ?_, ?_, ?_⟩
  · have h : AllRFussCatalan.Quasimodular.QMod.theta AllRFussCatalan.Quasimodular.QMod.E2 = AllRFussCatalan.Quasimodular.QMod.dE2 := by decide
    rw [← qModToQPoly_E2, ← qModToQPoly_E4, ← qModToQPoly_theta, h]
    unfold AllRFussCatalan.Quasimodular.QMod.dE2
    rw [qModToQPoly_smul, qModToQPoly_sub, qModToQPoly_mul, ofRatQ_ofFrac 1 12 (Nat.succ_pos 11)]; rfl
  · have h : AllRFussCatalan.Quasimodular.QMod.theta AllRFussCatalan.Quasimodular.QMod.E4 = AllRFussCatalan.Quasimodular.QMod.dE4 := by decide
    rw [← qModToQPoly_E2, ← qModToQPoly_E4, ← qModToQPoly_E6, ← qModToQPoly_theta, h]
    unfold AllRFussCatalan.Quasimodular.QMod.dE4
    rw [qModToQPoly_smul, qModToQPoly_sub, qModToQPoly_mul, ofRatQ_ofFrac 1 3 (Nat.succ_pos 2)]; rfl
  · have h : AllRFussCatalan.Quasimodular.QMod.theta AllRFussCatalan.Quasimodular.QMod.E6 = AllRFussCatalan.Quasimodular.QMod.dE6 := by decide
    rw [← qModToQPoly_E2, ← qModToQPoly_E4, ← qModToQPoly_E6, ← qModToQPoly_theta, h]
    unfold AllRFussCatalan.Quasimodular.QMod.dE6
    rw [qModToQPoly_smul, qModToQPoly_sub, qModToQPoly_mul, qModToQPoly_mul, ofRatQ_ofFrac 1 2 (Nat.succ_pos 1)]; rfl

/-! ### Block 4: `mapFPS : FPS QMod → FPS QPoly` Homomorphism & All Remaining Theorems -/

def mapFPS (F : AllRFussCatalan.FPS AllRFussCatalan.Quasimodular.QMod) : FPS QPoly :=
  fun n => qModToQPoly (F n)

theorem mapFPS_one : mapFPS AllRFussCatalan.FPS.one = FPS.one := by
  funext n; cases n with
  | zero => exact qModToQPoly_one
  | succ _ => exact qModToQPoly_zero

theorem mapFPS_X : mapFPS AllRFussCatalan.FPS.X = FPS.X := by
  funext n; cases n with
  | zero => exact qModToQPoly_zero
  | succ k => cases k with
    | zero => exact qModToQPoly_one
    | succ _ => exact qModToQPoly_zero

theorem mapFPS_add (F G : AllRFussCatalan.FPS AllRFussCatalan.Quasimodular.QMod) :
    mapFPS (AllRFussCatalan.FPS.add F G) = FPS.add (mapFPS F) (mapFPS G) := by
  funext n; exact qModToQPoly_add (F n) (G n)

theorem mapFPS_sub (F G : AllRFussCatalan.FPS AllRFussCatalan.Quasimodular.QMod) :
    mapFPS (AllRFussCatalan.FPS.sub F G) = FPS.sub (mapFPS F) (mapFPS G) := by
  funext n
  change qModToQPoly (AllRFussCatalan.Quasimodular.QMod.add (F n) (AllRFussCatalan.Quasimodular.QMod.neg (G n))) =
    QPoly.add (qModToQPoly (F n)) (QPoly.neg (qModToQPoly (G n)))
  rw [qModToQPoly_add, qModToQPoly_neg]

theorem mapFPS_smul (c : AllRFussCatalan.RatQ) (F : AllRFussCatalan.FPS AllRFussCatalan.Quasimodular.QMod) :
    mapFPS (AllRFussCatalan.FPS.smulQ c F) = FPS.smul (ofRatQ c) (mapFPS F) := by
  funext n; exact qModToQPoly_smul c (F n)

theorem mapFPS_mul (F G : AllRFussCatalan.FPS AllRFussCatalan.Quasimodular.QMod) :
    mapFPS (AllRFussCatalan.FPS.mul F G) = FPS.mul (mapFPS F) (mapFPS G) := by
  funext n
  unfold mapFPS AllRFussCatalan.FPS.mul FPS.mul
  rw [qModToQPoly_finSum]
  congr 1; funext i; exact qModToQPoly_mul (F i) (G (n - i))

theorem mapFPS_pow (F : AllRFussCatalan.FPS AllRFussCatalan.Quasimodular.QMod) (k : Nat) :
    mapFPS (AllRFussCatalan.FPS.pow F k) = FPS.pow (mapFPS F) k := by
  induction k with
  | zero => exact mapFPS_one
  | succ m ih =>
    unfold AllRFussCatalan.FPS.pow FPS.pow
    rw [mapFPS_mul, ih]

theorem mapFPS_comp (F G : AllRFussCatalan.FPS AllRFussCatalan.Quasimodular.QMod) :
    mapFPS (AllRFussCatalan.FPS.comp F G) = FPS.comp (mapFPS F) (mapFPS G) := by
  funext n
  unfold mapFPS AllRFussCatalan.FPS.comp FPS.comp
  rw [qModToQPoly_finSum]
  congr 1; funext j
  change qModToQPoly (AllRFussCatalan.Quasimodular.QMod.mul (F j) (AllRFussCatalan.FPS.pow G j n)) = _
  rw [qModToQPoly_mul]
  exact congrArg (QPoly.mul (qModToQPoly (F j))) (congrFun (mapFPS_pow G j) n)

theorem mapFPS_deriv (F : AllRFussCatalan.FPS AllRFussCatalan.Quasimodular.QMod) :
    mapFPS (AllRFussCatalan.FPS.deriv F) = FPS.deriv (mapFPS F) := by
  funext n
  unfold mapFPS AllRFussCatalan.FPS.deriv FPS.deriv
  change qModToQPoly (AllRFussCatalan.Quasimodular.QMod.smulQ (AllRFussCatalan.RatQ.ofNat (n + 1)) (F (n + 1))) = _
  rw [qModToQPoly_smul, ofRatQ_ofNat]; rfl

theorem mapFPS_invUnitPrefix (F : AllRFussCatalan.FPS AllRFussCatalan.Quasimodular.QMod) (k : Nat) :
    mapFPS (AllRFussCatalan.FPS.invUnitPrefix F k) = FPS.invUnitPrefix (mapFPS F) k := by
  induction k with
  | zero => funext m; exact qModToQPoly_one
  | succ j ih =>
    funext m
    change qModToQPoly (AllRFussCatalan.FPS.invUnitPrefix F (j + 1) m) = FPS.invUnitPrefix (mapFPS F) (j + 1) m
    unfold AllRFussCatalan.FPS.invUnitPrefix FPS.invUnitPrefix
    dsimp only
    split
    · change qModToQPoly (AllRFussCatalan.Quasimodular.QMod.neg _) = _
      rw [qModToQPoly_neg, qModToQPoly_finSum]
      congr 1; congr 1; funext i
      change qModToQPoly (AllRFussCatalan.Quasimodular.QMod.mul _ _) = _
      rw [qModToQPoly_mul]
      exact congrArg (QPoly.mul (qModToQPoly (F (j + 1 - i)))) (congrFun ih i)
    · exact congrFun ih m

theorem mapFPS_invUnit (F : AllRFussCatalan.FPS AllRFussCatalan.Quasimodular.QMod) :
    mapFPS (AllRFussCatalan.FPS.invUnit F) = FPS.invUnit (mapFPS F) := by
  funext n
  exact congrFun (mapFPS_invUnitPrefix F n) n

theorem mapFPS_logFPS (F : AllRFussCatalan.FPS AllRFussCatalan.Quasimodular.QMod) :
    mapFPS (AllRFussCatalan.FPS.logFPS F) = FPS.logFPS (mapFPS F) := by
  funext n
  cases n with
  | zero => exact qModToQPoly_zero
  | succ k =>
    change qModToQPoly (AllRFussCatalan.Quasimodular.QMod.smulQ
      (AllRFussCatalan.RatQ.inv (AllRFussCatalan.RatQ.ofNat (k + 1)))
      (AllRFussCatalan.FPS.mul (AllRFussCatalan.FPS.deriv F) (AllRFussCatalan.FPS.invUnit F) k)) = _
    rw [qModToQPoly_smul, ofRatQ_inv, ofRatQ_ofNat]
    have hm := congrFun (mapFPS_mul (AllRFussCatalan.FPS.deriv F) (AllRFussCatalan.FPS.invUnit F)) k
    rw [mapFPS_deriv, mapFPS_invUnit] at hm
    exact congrArg (QPoly.smul (((k + 1 : Nat) : Rat)⁻¹)) hm

theorem mapFPS_expFPSPrefix (F : AllRFussCatalan.FPS AllRFussCatalan.Quasimodular.QMod) (k : Nat) :
    mapFPS (AllRFussCatalan.FPS.expFPSPrefix F k) = FPS.expFPSPrefix (mapFPS F) k := by
  induction k with
  | zero => funext m; exact qModToQPoly_one
  | succ j ih =>
    funext m
    change qModToQPoly (AllRFussCatalan.FPS.expFPSPrefix F (j + 1) m) = FPS.expFPSPrefix (mapFPS F) (j + 1) m
    unfold AllRFussCatalan.FPS.expFPSPrefix FPS.expFPSPrefix
    dsimp only
    split
    · change qModToQPoly (AllRFussCatalan.Quasimodular.QMod.smulQ _ _) = _
      rw [qModToQPoly_smul, ofRatQ_inv, ofRatQ_ofNat, qModToQPoly_finSum]
      congr 1; congr 1; funext i
      change qModToQPoly (AllRFussCatalan.Quasimodular.QMod.mul _ _) = _
      rw [qModToQPoly_mul]
      have hd := congrFun (mapFPS_deriv F) i
      have hp := congrFun ih (j - i)
      exact (congrArg (fun x => QPoly.mul x (qModToQPoly (AllRFussCatalan.FPS.expFPSPrefix F j (j - i)))) hd).trans
        (congrArg (QPoly.mul (FPS.deriv (mapFPS F) i)) hp)
    · exact congrFun ih m

theorem mapFPS_expFPS (F : AllRFussCatalan.FPS AllRFussCatalan.Quasimodular.QMod) :
    mapFPS (AllRFussCatalan.FPS.expFPS F) = FPS.expFPS (mapFPS F) := by
  funext n
  exact congrFun (mapFPS_expFPSPrefix F n) n

theorem mapFPS_rpowFPS (r : AllRFussCatalan.RatQ) (F : AllRFussCatalan.FPS AllRFussCatalan.Quasimodular.QMod) :
    mapFPS (AllRFussCatalan.FPS.rpowFPS r F) = FPS.rpowFPS (ofRatQ r) (mapFPS F) := by
  unfold AllRFussCatalan.FPS.rpowFPS FPS.rpowFPS
  rw [mapFPS_expFPS, mapFPS_smul, mapFPS_logFPS]

theorem mapFPS_oneSubInvPow (a : AllRFussCatalan.RatQ) :
    mapFPS (AllRFussCatalan.FPS.oneSubInvPow a) = FPS.oneSubInvPow (ofRatQ a) := by
  funext n
  change qModToQPoly (AllRFussCatalan.Quasimodular.QMod.smulQ (AllRFussCatalan.negBinomCoeff a n) AllRFussCatalan.Quasimodular.QMod.one) = _
  rw [qModToQPoly_smul, qModToQPoly_one, ofRatQ_negBinomCoeff]; rfl

/-! #### Exact Correspondence of All Quasimodular & Divisor-Sum Objects -/

theorem qModToQPoly_Sigma1 : qModToQPoly AllRFussCatalan.Quasimodular.Sigma1 = Sigma1 := by
  unfold AllRFussCatalan.Quasimodular.Sigma1 Sigma1
  rw [qModToQPoly_smul, qModToQPoly_sub, qModToQPoly_one, qModToQPoly_E2,
    ofRatQ_ofFrac 1 24 (Nat.succ_pos 23)]; rfl

theorem qModToQPoly_Sigma3 : qModToQPoly AllRFussCatalan.Quasimodular.Sigma3 = Sigma3 := by
  unfold AllRFussCatalan.Quasimodular.Sigma3 Sigma3
  rw [qModToQPoly_smul, qModToQPoly_sub, qModToQPoly_E4, qModToQPoly_one,
    ofRatQ_ofFrac 1 240 (Nat.succ_pos 239)]; rfl

theorem qModToQPoly_Sigma5 : qModToQPoly AllRFussCatalan.Quasimodular.Sigma5 = Sigma5 := by
  unfold AllRFussCatalan.Quasimodular.Sigma5 Sigma5
  rw [qModToQPoly_smul, qModToQPoly_sub, qModToQPoly_one, qModToQPoly_E6,
    ofRatQ_ofFrac 1 504 (Nat.succ_pos 503)]; rfl

theorem qModToQPoly_tSigma1 : qModToQPoly AllRFussCatalan.Columns.tSigma1 = tSigma1 := by
  unfold AllRFussCatalan.Columns.tSigma1 tSigma1
  rw [qModToQPoly_theta, qModToQPoly_Sigma1]

theorem qModToQPoly_t2Sigma1 : qModToQPoly AllRFussCatalan.Columns.t2Sigma1 = t2Sigma1 := by
  unfold AllRFussCatalan.Columns.t2Sigma1 t2Sigma1
  rw [qModToQPoly_theta, qModToQPoly_tSigma1]

theorem qModToQPoly_tSigma3 : qModToQPoly AllRFussCatalan.Columns.tSigma3 = tSigma3 := by
  unfold AllRFussCatalan.Columns.tSigma3 tSigma3
  rw [qModToQPoly_theta, qModToQPoly_Sigma3]

theorem qModToQPoly_E12 : qModToQPoly AllRFussCatalan.Columns.E12 = E12 := by
  unfold AllRFussCatalan.Columns.E12 E12
  rw [qModToQPoly_add, qModToQPoly_smul, qModToQPoly_smul, qModToQPoly_mono, qModToQPoly_mono,
    ofRatQ_ofFrac 441 691 (Nat.succ_pos 690), ofRatQ_ofFrac 250 691 (Nat.succ_pos 690), ofRatQ_one]; rfl

theorem qModToQPoly_Delta : qModToQPoly AllRFussCatalan.Columns.Delta = Delta := by
  unfold AllRFussCatalan.Columns.Delta Delta
  rw [qModToQPoly_smul, qModToQPoly_sub, qModToQPoly_mono, qModToQPoly_mono,
    ofRatQ_ofFrac 1 1728 (Nat.succ_pos 1727), ofRatQ_one]; rfl

theorem qModToQPoly_cLadder (m : Nat) :
    qModToQPoly (AllRFussCatalan.Quasimodular.cLadder m) = cLadder m := by
  induction m with
  | zero => exact qModToQPoly_one
  | succ k ih =>
    unfold AllRFussCatalan.Quasimodular.cLadder cLadder
    rw [qModToQPoly_add, qModToQPoly_smul, qModToQPoly_theta, qModToQPoly_mul,
      qModToQPoly_E2, ih, ofRatQ_num]

theorem mapFPS_hQM : mapFPS AllRFussCatalan.Quasimodular.hQM = hQM := by
  funext m
  unfold mapFPS AllRFussCatalan.Quasimodular.hQM hQM
  rw [qModToQPoly_smul, ofRatQ_inv, ofRatQ_ofNat, fact_eq, qModToQPoly_cLadder]

theorem mapFPS_hQMEven : mapFPS AllRFussCatalan.Quasimodular.hQMEven = hQMEven := by
  funext n
  unfold mapFPS AllRFussCatalan.Quasimodular.hQMEven hQMEven
  split
  · exact congrFun mapFPS_hQM (n / 2)
  · exact qModToQPoly_zero

theorem mapFPS_gQM0 : mapFPS (AllRFussCatalan.Quasimodular.gQM 0) = gQM0 := by
  unfold AllRFussCatalan.Quasimodular.gQM AllRFussCatalan.Quasimodular.uQM gQM0
  rw [mapFPS_mul, mapFPS_X, mapFPS_mul, mapFPS_expFPS, mapFPS_smul, mapFPS_X, mapFPS_hQMEven]
  have hhalf : -(0 + AllRFussCatalan.RatQ.ofFrac 1 2) = AllRFussCatalan.RatQ.ofFrac (-1) 2 := by decide
  rw [hhalf, ofRatQ_ofFrac (-1) 2 (Nat.succ_pos 1)]
  rfl

theorem qModToQPoly_psiCoeff (k j : Nat) :
    qModToQPoly (AllRFussCatalan.Quasimodular.psiCoeff k j) = psiCoeff k j := by
  unfold AllRFussCatalan.Quasimodular.psiCoeff psiCoeff
  have h := congrFun (mapFPS_pow (AllRFussCatalan.FPS.invUnit AllRFussCatalan.Quasimodular.hQM) k) j
  rw [mapFPS_invUnit, mapFPS_hQM] at h
  exact h

theorem qModToQPoly_masterFormula (r : AllRFussCatalan.RatQ) (k : Nat) :
    qModToQPoly (AllRFussCatalan.Quasimodular.masterFormula r k) = masterFormula (ofRatQ r) k := by
  cases k with
  | zero => exact qModToQPoly_one
  | succ m =>
    unfold AllRFussCatalan.Quasimodular.masterFormula masterFormula
    dsimp only
    rw [qModToQPoly_finSum]
    congr 1; funext j
    rw [qModToQPoly_smul, ofRatQ_mul, ofRatQ_pow, ofRatQ_betaK, ofRatQ_inv, ofRatQ_ofNat,
      fact_eq, qModToQPoly_psiCoeff, ← Rat.div_def]

/-! #### Proofs of Theorems 2c, 2d, 3a, 3b, 3c, 3d, 4a, 4b -/

theorem isPhiQM_mapPhiQM : IsPhiQM (mapFPS AllRFussCatalan.Quasimodular.phiQM) := by
  refine ⟨?_, ?_⟩
  · change qModToQPoly (AllRFussCatalan.Quasimodular.phiQM 0) = QPoly.one
    rw [AllRFussCatalan.Quasimodular.phiQM_zero_at, qModToQPoly_one]
  · rw [← mapFPS_gQM0, ← mapFPS_comp, ← mapFPS_X, ← mapFPS_expFPS]
    intro n
    apply congrArg qModToQPoly
    have hg0 := AllRFussCatalan.Quasimodular.gQM_zero_at 0
    have hg1 := AllRFussCatalan.Quasimodular.gQM_one_at 0
    have hleft := AllRFussCatalan.Quasimodular.compInv_comp_left hg0 hg1
    have hci0 := AllRFussCatalan.LagrangeBurgers.compInv_zero_at (AllRFussCatalan.Quasimodular.gQM 0)
    have hcomp := (AllRFussCatalan.FPS.comp_assoc (AllRFussCatalan.FPS.expFPS AllRFussCatalan.FPS.X)
      (AllRFussCatalan.LagrangeBurgers.compInv (AllRFussCatalan.Quasimodular.gQM 0))
      (AllRFussCatalan.Quasimodular.gQM 0) hci0 hg0).trans
      ((AllRFussCatalan.FPS.comp_congr (AllRFussCatalan.FPS.Eqv.refl _) hleft).trans
        (AllRFussCatalan.FPS.comp_X_right _))
    exact hcomp n

theorem isPhiQM_unique (Ψ : FPS QPoly) (hΨ : IsPhiQM Ψ) :
    FPS.Eqv Ψ (mapFPS AllRFussCatalan.Quasimodular.phiQM) := by
  letI : AllRFussCatalan.CommQAlg QPoly := toInternalCommQAlg
  have hg0 : gQM0 0 = QPoly.zero := by
    rw [← mapFPS_gQM0]; exact (congrArg qModToQPoly (AllRFussCatalan.Quasimodular.gQM_zero_at 0)).trans qModToQPoly_zero
  have hg1 : gQM0 1 = QPoly.one := by
    rw [← mapFPS_gQM0]; exact (congrArg qModToQPoly (AllRFussCatalan.Quasimodular.gQM_one_at 0)).trans qModToQPoly_one
  let gInv := @AllRFussCatalan.LagrangeBurgers.compInv QPoly toInternalCommQAlg gQM0
  have hgi0 : gInv 0 = QPoly.zero := AllRFussCatalan.LagrangeBurgers.compInv_zero_at gQM0
  have hright : AllRFussCatalan.FPS.Eqv
      (@AllRFussCatalan.FPS.comp QPoly toInternalCommQAlg gQM0 gInv)
      (@AllRFussCatalan.FPS.X QPoly toInternalCommQAlg) :=
    AllRFussCatalan.LagrangeBurgers.comp_compInv gQM0 hg0 hg1
  have h1 : AllRFussCatalan.FPS.Eqv
      (@AllRFussCatalan.FPS.comp QPoly toInternalCommQAlg Ψ gQM0)
      (@AllRFussCatalan.FPS.comp QPoly toInternalCommQAlg (mapFPS AllRFussCatalan.Quasimodular.phiQM) gQM0) := by
    rw [fps_comp_bridge, fps_comp_bridge]
    exact fun n => (hΨ.2 n).trans (isPhiQM_mapPhiQM.2 n).symm
  have h2 := AllRFussCatalan.FPS.comp_congr h1 (AllRFussCatalan.FPS.Eqv.refl gInv)
  have hL : AllRFussCatalan.FPS.Eqv
      (@AllRFussCatalan.FPS.comp QPoly toInternalCommQAlg
        (@AllRFussCatalan.FPS.comp QPoly toInternalCommQAlg Ψ gQM0) gInv) Ψ :=
    (AllRFussCatalan.FPS.comp_assoc Ψ gQM0 gInv hg0 hgi0).trans
      ((AllRFussCatalan.FPS.comp_congr (AllRFussCatalan.FPS.Eqv.refl Ψ) hright).trans
        (AllRFussCatalan.FPS.comp_X_right Ψ))
  have hR : AllRFussCatalan.FPS.Eqv
      (@AllRFussCatalan.FPS.comp QPoly toInternalCommQAlg
        (@AllRFussCatalan.FPS.comp QPoly toInternalCommQAlg (mapFPS AllRFussCatalan.Quasimodular.phiQM) gQM0) gInv)
      (mapFPS AllRFussCatalan.Quasimodular.phiQM) :=
    (AllRFussCatalan.FPS.comp_assoc _ gQM0 gInv hg0 hgi0).trans
      ((AllRFussCatalan.FPS.comp_congr (AllRFussCatalan.FPS.Eqv.refl _) hright).trans
        (AllRFussCatalan.FPS.comp_X_right _))
  exact hL.symm.trans (h2.trans hR)

theorem masterFormula_eq_lagrangeFlow_proof :
    (∃ Φ : FPS QPoly, IsPhiQM Φ ∧ ∀ Ψ : FPS QPoly, IsPhiQM Ψ → FPS.Eqv Ψ Φ) ∧
    (∀ Φ : FPS QPoly, IsPhiQM Φ → ∀ r : Rat, IsLagrangeFlow r Φ (masterFormula r)) := by
  refine ⟨⟨mapFPS AllRFussCatalan.Quasimodular.phiQM, isPhiQM_mapPhiQM, isPhiQM_unique⟩, ?_⟩
  intro Φ hΦ r
  have hΦeq : FPS.Eqv Φ (mapFPS AllRFussCatalan.Quasimodular.phiQM) := isPhiQM_unique Φ hΦ
  have hMF : masterFormula r = mapFPS (AllRFussCatalan.Quasimodular.masterFormula (toRatQ r)) := by
    funext k
    have h := (qModToQPoly_masterFormula (toRatQ r) k).symm
    rw [ofRatQ_toRatQ] at h; exact h
  have hflow_eq : AllRFussCatalan.FPS.Eqv
      (AllRFussCatalan.Quasimodular.masterFormula (toRatQ r))
      (AllRFussCatalan.LagrangeBurgers.lagrangeFlow (toRatQ r) AllRFussCatalan.Quasimodular.phiQM) :=
    fun k => (AllRFussCatalan.Quasimodular.masterFormula_eq_lagrangeFlow (toRatQ r) k).symm
  have hfix_qmod := AllRFussCatalan.LagrangeBurgers.lagrangeFlow_fixed (toRatQ r)
    AllRFussCatalan.Quasimodular.phiQM AllRFussCatalan.Quasimodular.phiQM_zero_at
  have hfix_mf : AllRFussCatalan.FPS.Eqv
      (AllRFussCatalan.Quasimodular.masterFormula (toRatQ r))
      (AllRFussCatalan.FPS.comp AllRFussCatalan.Quasimodular.phiQM
        (AllRFussCatalan.FPS.mul AllRFussCatalan.FPS.X
          (AllRFussCatalan.FPS.rpowFPS (toRatQ r) (AllRFussCatalan.Quasimodular.masterFormula (toRatQ r))))) :=
    (hflow_eq.trans hfix_qmod).trans
      (AllRFussCatalan.FPS.comp_congr (AllRFussCatalan.FPS.Eqv.refl _)
        (AllRFussCatalan.FPS.mul_congr (AllRFussCatalan.FPS.Eqv.refl (@AllRFussCatalan.FPS.X AllRFussCatalan.Quasimodular.QMod _))
          (AllRFussCatalan.FPS.rpowFPS_congr (toRatQ r) hflow_eq.symm
            (AllRFussCatalan.LagrangeBurgers.lagrangeFlow_zero_at _ _))))
  refine ⟨rfl, ?_⟩
  intro n
  have h1 : masterFormula r n =
      FPS.comp (mapFPS AllRFussCatalan.Quasimodular.phiQM)
        (FPS.mul FPS.X (FPS.rpowFPS r (masterFormula r))) n := by
    rw [hMF]
    have h2 : mapFPS (AllRFussCatalan.Quasimodular.masterFormula (toRatQ r)) n =
        mapFPS (AllRFussCatalan.FPS.comp AllRFussCatalan.Quasimodular.phiQM
          (AllRFussCatalan.FPS.mul AllRFussCatalan.FPS.X
            (AllRFussCatalan.FPS.rpowFPS (toRatQ r) (AllRFussCatalan.Quasimodular.masterFormula (toRatQ r))))) n :=
      congrArg qModToQPoly (hfix_mf n)
    rw [mapFPS_comp, mapFPS_mul, mapFPS_X, mapFPS_rpowFPS, ofRatQ_toRatQ] at h2
    exact h2
  letI : AllRFussCatalan.CommQAlg QPoly := toInternalCommQAlg
  have hcomp_eq := AllRFussCatalan.FPS.comp_congr (R := QPoly) hΦeq
    (AllRFussCatalan.FPS.Eqv.refl (FPS.mul FPS.X (FPS.rpowFPS r (masterFormula r)))) n
  rw [fps_comp_bridge, fps_comp_bridge] at hcomp_eq
  exact h1.trans hcomp_eq.symm

theorem masterFormula_weight_grading_and_critical_parity_proof (r : Rat) :
    (∀ m : Nat, QPoly.isWeightLe (2 * (m / 2)) (masterFormula r (m + 1))) ∧
    (∀ m j : Nat, j ≤ m / 2 →
      QPoly.weightProj (2 * j) (masterFormula r (m + 1)) =
        QPoly.smul (betaK r (m + 1) ^ (m - 2 * j) / (((m + 1) * fact (m - 2 * j) : Nat) : Rat)) (psiCoeff (m + 1) j)) ∧
    (∀ m : Nat, let k := 2 * (m + 1); masterFormula (-(1 : Rat) / 2 - ((k : Rat)⁻¹)) k = QPoly.zero) ∧
    (∀ m : Nat, let k := 2 * m + 1
      masterFormula (-(1 : Rat) / 2 - ((k : Rat)⁻¹)) k = QPoly.smul ((k : Rat)⁻¹) (psiCoeff k m) ∧
      QPoly.isHomog (2 * m) (masterFormula (-(1 : Rat) / 2 - ((k : Rat)⁻¹)) k)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m
    rw [← ofRatQ_toRatQ r, ← qModToQPoly_masterFormula]
    exact qModToQPoly_isWeightLe (AllRFussCatalan.Quasimodular.masterFormula_weight_bound (toRatQ r) m)
  · intro m j hj
    rw [← ofRatQ_toRatQ r, ← qModToQPoly_masterFormula, ← qModToQPoly_weightProj]
    rw [AllRFussCatalan.Quasimodular.masterFormula_weight_slice (toRatQ r) m j hj]
    rw [qModToQPoly_smul, ofRatQ_mul, ofRatQ_pow, ofRatQ_betaK, ofRatQ_inv, ofRatQ_ofNat,
      fact_eq, qModToQPoly_psiCoeff, ← Rat.div_def]
  · intro m
    dsimp only
    let k := 2 * (m + 1)
    have hr : (-(1 : Rat) / 2 - ((k : Rat)⁻¹)) =
        ofRatQ (-(AllRFussCatalan.RatQ.ofFrac 1 2) - AllRFussCatalan.RatQ.inv (AllRFussCatalan.RatQ.ofNat k)) := by
      rw [ofRatQ_sub, ofRatQ_neg, ofRatQ_ofFrac 1 2 (Nat.succ_pos 1), ofRatQ_inv, ofRatQ_ofNat]
      have hn : -((1 : Rat) / (2 : Rat)) = -(1 : Rat) / 2 := by
        rw [Rat.div_def, Rat.div_def, Rat.neg_mul]
      exact congrArg (fun x => x - ((k : Rat)⁻¹)) hn.symm
    rw [hr, ← qModToQPoly_masterFormula]
    have hv := AllRFussCatalan.Quasimodular.masterFormula_even_vanish m
    dsimp only at hv
    rw [hv, qModToQPoly_zero]
  · intro m
    dsimp only
    let k := 2 * m + 1
    have hr : (-(1 : Rat) / 2 - ((k : Rat)⁻¹)) =
        ofRatQ (-(AllRFussCatalan.RatQ.ofFrac 1 2) - AllRFussCatalan.RatQ.inv (AllRFussCatalan.RatQ.ofNat k)) := by
      rw [ofRatQ_sub, ofRatQ_neg, ofRatQ_ofFrac 1 2 (Nat.succ_pos 1), ofRatQ_inv, ofRatQ_ofNat]
      have hn : -((1 : Rat) / (2 : Rat)) = -(1 : Rat) / 2 := by
        rw [Rat.div_def, Rat.div_def, Rat.neg_mul]
      exact congrArg (fun x => x - ((k : Rat)⁻¹)) hn.symm
    rw [hr, ← qModToQPoly_masterFormula]
    have hp := AllRFussCatalan.Quasimodular.masterFormula_odd_pure_top m
    have hh := AllRFussCatalan.Quasimodular.masterFormula_odd_pure_top_isHomog m
    dsimp only at hp hh
    refine ⟨?_, qModToQPoly_isHomog hh⟩
    rw [hp, qModToQPoly_smul, ofRatQ_inv, ofRatQ_ofNat, qModToQPoly_psiCoeff]

theorem columns_1_to_5_all_r_proof (r : Rat) :
    masterFormula r 1 = QPoly.one ∧
    masterFormula r 2 = QPoly.smul (fussCatalan r 2) QPoly.one ∧
    masterFormula r 3 = QPoly.add (QPoly.smul (fussCatalan r 3) QPoly.one) Sigma1 ∧
    masterFormula r 4 = QPoly.add (QPoly.smul (fussCatalan r 4) QPoly.one) (QPoly.smul (betaK r 4) Sigma1) ∧
    masterFormula r 5 = QPoly.add (QPoly.add (QPoly.add
      (QPoly.smul (fussCatalan r 5) QPoly.one) (QPoly.smul (((1 : Rat) / 2) * betaK r 5 ^ 2) Sigma1))
      (QPoly.smul (-(5 : Rat) / 4) tSigma1)) (QPoly.smul ((9 : Rat) / 8) Sigma3) := by
  rw [← ofRatQ_toRatQ r]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← qModToQPoly_masterFormula, AllRFussCatalan.Columns.column1_all_r, qModToQPoly_one]
  · rw [← qModToQPoly_masterFormula, AllRFussCatalan.Columns.column2_divisor_all_r,
      qModToQPoly_smul, ofRatQ_fussCatalan, qModToQPoly_one]
  · rw [← qModToQPoly_masterFormula, AllRFussCatalan.Columns.column3_divisor_all_r,
      qModToQPoly_add, qModToQPoly_smul, ofRatQ_fussCatalan, qModToQPoly_one, qModToQPoly_Sigma1]
  · rw [← qModToQPoly_masterFormula, AllRFussCatalan.Columns.column4_divisor_all_r,
      qModToQPoly_add, qModToQPoly_smul, qModToQPoly_smul, ofRatQ_fussCatalan, ofRatQ_pow,
      ofRatQ_betaK, Rat.pow_one, qModToQPoly_one, qModToQPoly_Sigma1]
  · rw [← qModToQPoly_masterFormula, AllRFussCatalan.Columns.column5_divisor_all_r,
      qModToQPoly_add, qModToQPoly_add, qModToQPoly_add,
      qModToQPoly_smul, qModToQPoly_smul, qModToQPoly_smul, qModToQPoly_smul,
      ofRatQ_fussCatalan, ofRatQ_mul, ofRatQ_pow, ofRatQ_betaK,
      ofRatQ_ofFrac 1 2 (Nat.succ_pos 1), ofRatQ_ofFrac (-5) 4 (Nat.succ_pos 3),
      ofRatQ_ofFrac 9 8 (Nat.succ_pos 7),
      qModToQPoly_one, qModToQPoly_Sigma1, qModToQPoly_tSigma1, qModToQPoly_Sigma3]; rfl

theorem columns_6_to_8_all_r_proof (r : Rat) :
    masterFormula r 6 = QPoly.add (QPoly.add (QPoly.add
      (QPoly.smul (fussCatalan r 6) QPoly.one) (QPoly.smul (((1 : Rat) / 6) * betaK r 6 ^ 3) Sigma1))
      (QPoly.smul ((-(3 : Rat) / 2) * betaK r 6) tSigma1)) (QPoly.smul (((4 : Rat) / 3) * betaK r 6) Sigma3) ∧
    masterFormula r 7 = QPoly.add (QPoly.add (QPoly.add (QPoly.add (QPoly.add (QPoly.add
      (QPoly.smul (fussCatalan r 7) QPoly.one) (QPoly.smul (((1 : Rat) / 24) * betaK r 7 ^ 4) Sigma1))
      (QPoly.smul ((-(7 : Rat) / 8) * betaK r 7 ^ 2) tSigma1)) (QPoly.smul (((37 : Rat) / 48) * betaK r 7 ^ 2) Sigma3))
      (QPoly.smul ((49 : Rat) / 48) t2Sigma1)) (QPoly.smul (-(259 : Rat) / 192) tSigma3)) (QPoly.smul ((45 : Rat) / 128) Sigma5) ∧
    masterFormula r 8 = QPoly.add (QPoly.add (QPoly.add (QPoly.add (QPoly.add (QPoly.add
      (QPoly.smul (fussCatalan r 8) QPoly.one) (QPoly.smul (((1 : Rat) / 120) * betaK r 8 ^ 5) Sigma1))
      (QPoly.smul ((-(1 : Rat) / 3) * betaK r 8 ^ 3) tSigma1)) (QPoly.smul (((7 : Rat) / 24) * betaK r 8 ^ 3) Sigma3))
      (QPoly.smul (((4 : Rat) / 3) * betaK r 8) t2Sigma1)) (QPoly.smul ((-(7 : Rat) / 4) * betaK r 8) tSigma3))
      (QPoly.smul (((9 : Rat) / 20) * betaK r 8) Sigma5) := by
  rw [← ofRatQ_toRatQ r]
  refine ⟨?_, ?_, ?_⟩
  · rw [← qModToQPoly_masterFormula, AllRFussCatalan.Columns.column6_divisor_all_r]
    simp only [qModToQPoly_add, qModToQPoly_smul, ofRatQ_fussCatalan, ofRatQ_mul, ofRatQ_pow,
      ofRatQ_betaK, Rat.pow_one,
      ofRatQ_ofFrac 1 6 (Nat.succ_pos 5), ofRatQ_ofFrac (-3) 2 (Nat.succ_pos 1),
      ofRatQ_ofFrac 4 3 (Nat.succ_pos 2),
      qModToQPoly_one, qModToQPoly_Sigma1, qModToQPoly_tSigma1, qModToQPoly_Sigma3]; rfl
  · rw [← qModToQPoly_masterFormula, AllRFussCatalan.Columns.column7_divisor_all_r]
    simp only [qModToQPoly_add, qModToQPoly_smul, ofRatQ_fussCatalan, ofRatQ_mul, ofRatQ_pow,
      ofRatQ_betaK,
      ofRatQ_ofFrac 1 24 (Nat.succ_pos 23), ofRatQ_ofFrac (-7) 8 (Nat.succ_pos 7),
      ofRatQ_ofFrac 37 48 (Nat.succ_pos 47), ofRatQ_ofFrac 49 48 (Nat.succ_pos 47),
      ofRatQ_ofFrac (-259) 192 (Nat.succ_pos 191), ofRatQ_ofFrac 45 128 (Nat.succ_pos 127),
      qModToQPoly_one, qModToQPoly_Sigma1, qModToQPoly_tSigma1, qModToQPoly_Sigma3,
      qModToQPoly_t2Sigma1, qModToQPoly_tSigma3, qModToQPoly_Sigma5]; rfl
  · rw [← qModToQPoly_masterFormula, AllRFussCatalan.Columns.column8_divisor_all_r]
    simp only [qModToQPoly_add, qModToQPoly_smul, ofRatQ_fussCatalan, ofRatQ_mul, ofRatQ_pow,
      ofRatQ_betaK, Rat.pow_one,
      ofRatQ_ofFrac 1 120 (Nat.succ_pos 119), ofRatQ_ofFrac (-1) 3 (Nat.succ_pos 2),
      ofRatQ_ofFrac 7 24 (Nat.succ_pos 23), ofRatQ_ofFrac 4 3 (Nat.succ_pos 2),
      ofRatQ_ofFrac (-7) 4 (Nat.succ_pos 3), ofRatQ_ofFrac 9 20 (Nat.succ_pos 19),
      qModToQPoly_one, qModToQPoly_Sigma1, qModToQPoly_tSigma1, qModToQPoly_Sigma3,
      qModToQPoly_t2Sigma1, qModToQPoly_tSigma3, qModToQPoly_Sigma5]; rfl

theorem k6_burgers_cube_completion_proof (r : Rat) (Φ : FPS QPoly) (hΦ : IsPhiQM Φ) :
    QPoly.mul Sigma1 Sigma1 =
      QPoly.add (QPoly.add (QPoly.smul ((1 : Rat) / 12) Sigma1) (QPoly.smul (-(1 : Rat) / 2) tSigma1))
        (QPoly.smul ((5 : Rat) / 12) Sigma3) ∧
    QPoly.add (FPS.mul (FPS.oneSubInvPow (r * 6)) (FPS.sub Φ (FPS.oneSubInvPow 1)) 6)
      (QPoly.smul (3 * r) (QPoly.mul Sigma1 Sigma1)) =
    QPoly.add (QPoly.add (QPoly.smul (((1 : Rat) / 6) * betaK r 6 ^ 3) Sigma1)
      (QPoly.smul ((-(3 : Rat) / 2) * betaK r 6) tSigma1)) (QPoly.smul (((4 : Rat) / 3) * betaK r 6) Sigma3) := by
  refine ⟨?_, ?_⟩
  · rw [← qModToQPoly_Sigma1, ← qModToQPoly_mul, AllRFussCatalan.Columns.sigma1_sq_closure,
      qModToQPoly_add, qModToQPoly_add, qModToQPoly_smul, qModToQPoly_smul, qModToQPoly_smul,
      ofRatQ_ofFrac 1 12 (Nat.succ_pos 11), ofRatQ_ofFrac (-1) 2 (Nat.succ_pos 1),
      ofRatQ_ofFrac 5 12 (Nat.succ_pos 11), qModToQPoly_Sigma1, qModToQPoly_tSigma1, qModToQPoly_Sigma3]; rfl
  · have hΦeq : Φ = mapFPS AllRFussCatalan.Quasimodular.phiQM := funext (isPhiQM_unique Φ hΦ)
    have heQM : FPS.sub Φ (FPS.oneSubInvPow 1) = mapFPS AllRFussCatalan.Quasimodular.eQM := by
      rw [hΦeq]
      unfold AllRFussCatalan.Quasimodular.eQM
      rw [mapFPS_sub, mapFPS_oneSubInvPow, ofRatQ_one]
    rw [heQM, ← ofRatQ_toRatQ r]
    have h4 := (AllRFussCatalan.Columns.k6_burgers_cube_completion (toRatQ r)).2.2.2
    have h4' := congrArg qModToQPoly h4
    simp only [qModToQPoly_add, qModToQPoly_smul, qModToQPoly_mul, qModToQPoly_Sigma1,
      ofRatQ_mul, ofRatQ_ofNat, ofRatQ_pow, ofRatQ_betaK, Rat.pow_one,
      ofRatQ_ofFrac 1 6 (Nat.succ_pos 5), ofRatQ_ofFrac (-3) 2 (Nat.succ_pos 1),
      ofRatQ_ofFrac 4 3 (Nat.succ_pos 2),
      qModToQPoly_tSigma1, qModToQPoly_Sigma3, Rat.natCast_ofNat] at h4'
    have hmul6 := congrFun (mapFPS_mul
      (AllRFussCatalan.FPS.oneSubInvPow (toRatQ r * AllRFussCatalan.RatQ.ofNat 6))
      AllRFussCatalan.Quasimodular.eQM) 6
    rw [mapFPS_oneSubInvPow, ofRatQ_mul, ofRatQ_ofNat] at hmul6
    change qModToQPoly (AllRFussCatalan.FPS.mul
      (AllRFussCatalan.FPS.oneSubInvPow (toRatQ r * AllRFussCatalan.RatQ.ofNat 6))
      AllRFussCatalan.Quasimodular.eQM 6) = _ at hmul6
    rw [hmul6] at h4'
    exact h4'

theorem root_collapse_dichotomy_vs_fussCatalan_proof (r : Rat) :
    (((1 : Rat) / 2) * betaK r 5 ^ 2 = ((1 : Rat) / 8) * (10 * r + 7) ^ 2) ∧
    (((1 : Rat) / 6) * betaK r 6 ^ 3 = ((4 : Rat) / 3) * (3 * r + 2) ^ 3) ∧
    (∀ k s : Nat, 0 < k → s < k - 1 → fussCatalan ((s : Rat) / (k : Rat) - 1) k = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← ofRatQ_toRatQ r]
    have h := congrArg ofRatQ (AllRFussCatalan.Columns.k5_sigma1_coeff_perfect_square (toRatQ r))
    rw [ofRatQ_mul, ofRatQ_mul, ofRatQ_pow, ofRatQ_pow, ofRatQ_betaK,
      ofRatQ_add, ofRatQ_mul, ofRatQ_ofNat, ofRatQ_num, Rat.natCast_ofNat,
      ofRatQ_ofFrac 1 2 (Nat.succ_pos 1), ofRatQ_ofFrac 1 8 (Nat.succ_pos 7)] at h
    exact h
  · rw [← ofRatQ_toRatQ r]
    have h := congrArg ofRatQ (AllRFussCatalan.Columns.k6_sigma1_coeff_exact_cube (toRatQ r))
    rw [ofRatQ_mul, ofRatQ_mul, ofRatQ_pow, ofRatQ_pow, ofRatQ_betaK,
      ofRatQ_add, ofRatQ_mul, ofRatQ_ofNat, ofRatQ_num, Rat.natCast_ofNat,
      ofRatQ_ofFrac 1 6 (Nat.succ_pos 5), ofRatQ_ofFrac 4 3 (Nat.succ_pos 2)] at h
    exact h
  · intro k s hk hs
    have h := congrArg ofRatQ (AllRFussCatalan.Columns.fussCatalan_distinct_roots k s hk hs)
    rw [ofRatQ_fussCatalan, ofRatQ_sub, ofRatQ_mul, ofRatQ_inv, ofRatQ_ofNat, ofRatQ_ofNat,
      ofRatQ_one, ofRatQ_zero, ← Rat.div_def] at h
    exact h

theorem k13_ramanujan_delta_decomp1_proof (r : Rat) :
    ∃ P : QPoly, QPoly.isHomog 10 P ∧
      QPoly.weightProj 12 (masterFormula r 13) =
        QPoly.add (QPoly.add (QPoly.smul ((231 : Rat) / 54525952) E12)
          (QPoly.smul (-(109967 : Rat) / 150450048000) Delta)) (QPoly.theta P) := by
  refine ⟨qModToQPoly AllRFussCatalan.Columns.P10_k13,
    qModToQPoly_isHomog AllRFussCatalan.Columns.isHomog_P10_k13, ?_⟩
  rw [← ofRatQ_toRatQ r, ← qModToQPoly_masterFormula, ← qModToQPoly_weightProj,
    AllRFussCatalan.Columns.k13_ramanujan_delta_decomp1 (toRatQ r),
    qModToQPoly_add, qModToQPoly_add, qModToQPoly_smul, qModToQPoly_smul, qModToQPoly_theta,
    ofRatQ_ofFrac 231 54525952 (Nat.succ_pos _), ofRatQ_ofFrac (-109967) 150450048000 (Nat.succ_pos _),
    qModToQPoly_E12, qModToQPoly_Delta]; rfl

theorem k13_ramanujan_delta_decomp2_proof (r : Rat) :
    ∃ Q : QPoly, QPoly.isHomog 10 Q ∧
      QPoly.weightProj 12 (masterFormula r 13) =
        QPoly.add (QPoly.add (QPoly.smul ((162443 : Rat) / 86082335539200) E12)
          (QPoly.smul ((32539 : Rat) / 40120012800) Delta)) (QPoly.mul QPoly.E2 Q) := by
  refine ⟨qModToQPoly AllRFussCatalan.Columns.Q10_k13,
    qModToQPoly_isHomog AllRFussCatalan.Columns.isHomog_Q10_k13, ?_⟩
  rw [← ofRatQ_toRatQ r, ← qModToQPoly_masterFormula, ← qModToQPoly_weightProj,
    AllRFussCatalan.Columns.k13_ramanujan_delta_decomp2 (toRatQ r),
    qModToQPoly_add, qModToQPoly_add, qModToQPoly_smul, qModToQPoly_smul, qModToQPoly_mul,
    ofRatQ_ofFrac 162443 86082335539200 (Nat.succ_pos _), ofRatQ_ofFrac 32539 40120012800 (Nat.succ_pos _),
    qModToQPoly_E12, qModToQPoly_Delta, qModToQPoly_E2]; rfl

end FussCatalanBridge

end
