/-
Copyright (c) 2026 Foundation-0 / math0 contributors.
Released under Apache 2.0 license.

Exact Symbolic All-`r` Columns `k = 1..8`, `k = 6` Burgers Cube Completion,
Mystery A Structural Root Dichotomy, and Exact `k = 13` Ramanujan `Δ` Onset.

All theorems in this file are proved strictly in Pure-`Init` Lean 4.36.0
under default kernel limits (zero `Mathlib`, zero `sorry`, zero `native_decide`,
zero `set_option maxRecDepth`, axioms strictly `[]` or `[propext]`).
-/
import AllRFussCatalan.QuasimodularRing

namespace AllRFussCatalan
namespace Columns

open Quasimodular

/-! ### 1. Divisor-Sum Derivatives, Weight-12 Modular Basis, and Ramanujan Closure -/

/-- First `θ`-derivative `θΣ₁ = q d/dq Σ₁` (weight 4). -/
def tSigma1 : QMod := QMod.theta Sigma1

/-- Second `θ`-derivative `θ²Σ₁` (weight 6). -/
def t2Sigma1 : QMod := QMod.theta tSigma1

/-- First `θ`-derivative `θΣ₃` (weight 6). -/
def tSigma3 : QMod := QMod.theta Sigma3

/-- Normalized weight-12 Eisenstein series `E₁₂ = (441/691) E₄³ + (250/691) E₆²`. -/
def E12 : QMod :=
  QMod.add
    (QMod.smulQ (RatQ.ofFrac 441 691) (QMod.mono (0, 3, 0) 1))
    (QMod.smulQ (RatQ.ofFrac 250 691) (QMod.mono (0, 0, 2) 1))

/-- Ramanujan discriminant cusp form `Δ = (E₄³ - E₆²) / 1728 = ∑_{n≥1} τ(n) q^n`. -/
def Delta : QMod :=
  QMod.smulQ (RatQ.ofFrac 1 1728)
    (QMod.sub (QMod.mono (0, 3, 0) 1) (QMod.mono (0, 0, 2) 1))

theorem isHomog_E12 : QMod.isHomog 12 E12 :=
  QMod.isHomog_add
    (QMod.isHomog_smulQ _ (QMod.isHomog_mono (0, 3, 0) 1))
    (QMod.isHomog_smulQ _ (QMod.isHomog_mono (0, 0, 2) 1))

theorem isHomog_Delta : QMod.isHomog 12 Delta :=
  QMod.isHomog_smulQ _
    (QMod.isHomog_add (QMod.isHomog_mono (0, 3, 0) 1)
      (QMod.isHomog_neg (QMod.isHomog_mono (0, 0, 2) 1)))

theorem evalConst_E12 : QMod.evalConst E12 = 1 := by decide
theorem evalConst_Delta : QMod.evalConst Delta = 0 := by decide
theorem evalConst_Sigma1 : QMod.evalConst Sigma1 = 0 := by decide
theorem evalConst_Sigma3 : QMod.evalConst Sigma3 = 0 := by decide
theorem evalConst_Sigma5 : QMod.evalConst Sigma5 = 0 := by decide
theorem evalConst_tSigma1 : QMod.evalConst tSigma1 = 0 := by decide
theorem evalConst_t2Sigma1 : QMod.evalConst t2Sigma1 = 0 := by decide
theorem evalConst_tSigma3 : QMod.evalConst tSigma3 = 0 := by decide

/-- **Ramanujan Quadratic Closure Identity:**
    `Σ₁² = (1/12) Σ₁ - (1/2) θΣ₁ + (5/12) Σ₃` in `ℚ[E₂, E₄, E₆]`. -/
theorem sigma1_sq_closure :
    QMod.mul Sigma1 Sigma1 =
      QMod.add
        (QMod.add
          (QMod.smulQ (RatQ.ofFrac 1 12) Sigma1)
          (QMod.smulQ (RatQ.ofFrac (-1) 2) tSigma1))
        (QMod.smulQ (RatQ.ofFrac 5 12) Sigma3) := by
  decide

/-! ### 2. Symbolic `PolyQMod` Bridges for `fussCatalan` and `negBinomCoeff` -/

private theorem smulQ_sub_one (a b : RatQ) :
    QMod.sub (QMod.smulQ a QMod.one) (QMod.smulQ b QMod.one) = QMod.smulQ (a - b) QMod.one := by
  change QMod.add (QMod.smulQ a QMod.one) (QMod.neg (QMod.smulQ b QMod.one)) = QMod.smulQ (a - b) QMod.one
  rw [QMod.neg_eq_smulQ, ← QMod.mul_smulQ, ← QMod.add_smulQ]
  apply congrArg (fun q => QMod.smulQ q QMod.one)
  have hneg1 : (-1 : RatQ) * b = -b := by rw [RatQ.neg_mul, RatQ.one_mul]
  rw [hneg1]; rfl

private theorem smulQ_one_mul_smulQ_one (a b : RatQ) :
    QMod.mul (QMod.smulQ a QMod.one) (QMod.smulQ b QMod.one) = QMod.smulQ (a * b) QMod.one := by
  rw [QMod.smulQ_mul_left, QMod.one_mul, ← QMod.mul_smulQ]

private theorem add_smulQ_one (a : RatQ) :
    QMod.add (QMod.smulQ a QMod.one) QMod.one = QMod.smulQ (a + 1) QMod.one := by
  calc
    QMod.add (QMod.smulQ a QMod.one) QMod.one
        = QMod.add (QMod.smulQ a QMod.one) (QMod.smulQ 1 QMod.one) :=
          congrArg (QMod.add (QMod.smulQ a QMod.one)) (QMod.one_smulQ QMod.one).symm
    _ = QMod.smulQ (a + 1) QMod.one := (QMod.add_smulQ a 1 QMod.one).symm

/-- Symbolic falling factorial `x (x - 1) ⋯ (x - n + 1)` in `QMod[r]`. -/
def fallingFactPoly (x : PolyQMod) : Nat → PolyQMod
  | 0 => PolyQMod.one
  | n + 1 =>
      PolyQMod.mul (fallingFactPoly x n)
        (PolyQMod.sub x (PolyQMod.const (QMod.smulQ (RatQ.ofNat n) QMod.one)))

theorem eval_fallingFactPoly (x : PolyQMod) (a : RatQ) (r : RatQ)
    (hx : PolyQMod.eval x r = QMod.smulQ a QMod.one) (n : Nat) :
    PolyQMod.eval (fallingFactPoly x n) r = QMod.smulQ (fallingFact a n) QMod.one := by
  induction n with
  | zero =>
    unfold fallingFactPoly fallingFact
    rw [PolyQMod.eval_one]
    exact (QMod.one_smulQ QMod.one).symm
  | succ n ih =>
    unfold fallingFactPoly fallingFact
    rw [PolyQMod.eval_mul, PolyQMod.eval_sub, PolyQMod.eval_const, ih, hx,
        smulQ_sub_one, smulQ_one_mul_smulQ_one]

/-- Symbolic Fuss-Catalan polynomial `C_k^{(r+1)} ∈ QMod[r]`. -/
def fussCatalanPoly : Nat → PolyQMod
  | 0 => PolyQMod.one
  | k + 1 =>
      let x := PolyQMod.smulQ (RatQ.ofNat (k + 1)) (PolyQMod.add PolyQMod.varR PolyQMod.one)
      PolyQMod.smulQ (RatQ.inv (RatQ.ofNat (k + 1)) * RatQ.inv (RatQ.ofNat (fact k)))
        (fallingFactPoly x k)

theorem eval_fussCatalanPoly (k : Nat) (r : RatQ) :
    PolyQMod.eval (fussCatalanPoly k) r = QMod.smulQ (fussCatalan r k) QMod.one := by
  cases k with
  | zero =>
    unfold fussCatalanPoly fussCatalan
    rw [PolyQMod.eval_one]
    exact (QMod.one_smulQ QMod.one).symm
  | succ k =>
    unfold fussCatalanPoly fussCatalan binomQ
    dsimp only
    have hx : PolyQMod.eval
        (PolyQMod.smulQ (RatQ.ofNat (k + 1)) (PolyQMod.add PolyQMod.varR PolyQMod.one)) r =
        QMod.smulQ ((r + 1) * RatQ.ofNat (k + 1)) QMod.one := by
      rw [PolyQMod.eval_smulQ, PolyQMod.eval_add, PolyQMod.eval_varR, PolyQMod.eval_one,
          add_smulQ_one, ← QMod.mul_smulQ, RatQ.mul_comm]
    rw [PolyQMod.eval_smulQ, eval_fallingFactPoly _ ((r + 1) * RatQ.ofNat (k + 1)) r hx k,
        ← QMod.mul_smulQ]
    apply congrArg (fun q => QMod.smulQ q QMod.one)
    simp only [RatQ.mul_assoc, RatQ.mul_comm, RatQ.mul_left_comm]

/-- Symbolic negative-binomial coefficient `C(a + k - 1, k)` in `QMod[r]`. -/
def negBinomPoly (a : PolyQMod) : Nat → PolyQMod
  | 0 => PolyQMod.one
  | m + 1 =>
      let x := PolyQMod.add a (PolyQMod.const (QMod.smulQ (RatQ.ofNat m) QMod.one))
      PolyQMod.smulQ (RatQ.inv (RatQ.ofNat (fact (m + 1)))) (fallingFactPoly x (m + 1))

theorem eval_negBinomPoly (a : PolyQMod) (aVal r : RatQ)
    (ha : PolyQMod.eval a r = QMod.smulQ aVal QMod.one) (k : Nat) :
    PolyQMod.eval (negBinomPoly a k) r = QMod.smulQ (negBinomCoeff aVal k) QMod.one := by
  cases k with
  | zero =>
    unfold negBinomPoly negBinomCoeff
    rw [PolyQMod.eval_one]
    exact (QMod.one_smulQ QMod.one).symm
  | succ m =>
    unfold negBinomPoly negBinomCoeff binomQ
    dsimp only
    have hx : PolyQMod.eval
        (PolyQMod.add a (PolyQMod.const (QMod.smulQ (RatQ.ofNat m) QMod.one))) r =
        QMod.smulQ (aVal + RatQ.ofNat m) QMod.one := by
      rw [PolyQMod.eval_add, PolyQMod.eval_const, ha, ← QMod.add_smulQ]
    rw [PolyQMod.eval_smulQ, eval_fallingFactPoly _ (aVal + RatQ.ofNat m) r hx (m + 1),
        ← QMod.mul_smulQ, RatQ.mul_comm]

/-- Helper for evaluating `PolyQMod.smulQ c (PolyQMod.smulQMod w (PolyQMod.pow (PolyQMod.betaPoly k) d))`. -/
private theorem eval_betaTerm (k d : Nat) (c : RatQ) (w : QMod) (r : RatQ) :
    PolyQMod.eval
      (PolyQMod.smulQ c (PolyQMod.smulQMod w (PolyQMod.pow (PolyQMod.betaPoly k) d))) r =
      QMod.smulQ (c * betaK r k ^ d) w := by
  rw [PolyQMod.eval_smulQ, PolyQMod.eval_smulQMod, PolyQMod.eval_betaPoly_pow,
      QMod.smulQ_mul_right, QMod.mul_one, ← QMod.mul_smulQ]

/-- Univariate `RatQ` polynomial `[c₀, c₁, ...]` embedded in `PolyQMod`. -/
def ofRatPoly (cs : List RatQ) : PolyQMod :=
  PolyQMod.trim (cs.map (fun q => QMod.smulQ q QMod.one))

def evalRatHorner (cs : List RatQ) (r : RatQ) : RatQ :=
  match cs with
  | [] => 0
  | c :: rest => c + r * evalRatHorner rest r

theorem eval_ofRatPoly (cs : List RatQ) (r : RatQ) :
    PolyQMod.eval (ofRatPoly cs) r = QMod.smulQ (evalRatHorner cs r) QMod.one := by
  unfold ofRatPoly
  rw [PolyQMod.eval_trim]
  induction cs with
  | nil =>
    change QMod.zero = QMod.smulQ 0 QMod.one
    exact (QMod.zero_smulQ QMod.one).symm
  | cons c rest ih =>
    unfold List.map PolyQMod.eval evalRatHorner
    rw [ih, ← QMod.mul_smulQ, ← QMod.add_smulQ]

/-! ### 3. Stepped Kernel-Verified Table of `cLadder 0..6`, `hQM 0..6`, and `Ψ_{k, j}` -/

private theorem psiCoeff_add (a b j : Nat) :
    psiCoeff (a + b) j =
      CommQAlg.finSum (j + 1) (fun i => QMod.mul (psiCoeff a i) (psiCoeff b (j - i))) := by
  unfold psiCoeff
  exact FPS.pow_add (FPS.invUnit hQM) a b j


private def qLit (n : Int) (d : Nat) (hd : 0 < d := by decide)
    (hg : myGcd n.natAbs d = 1 := by decide) : RatQ := ⟨n, d, hd, hg⟩

private def c4_lit : QMod := ⟨[((0, 2, 0), qLit (-4) 1), ((1, 0, 1), qLit 64 3), ((2, 1, 0), qLit (-28) 1), ((4, 0, 0), qLit 35 3)], by decide⟩
private def c5_lit : QMod := ⟨[((0, 1, 1), qLit 64 9), ((1, 2, 0), qLit (-220) 3), ((2, 0, 1), qLit 1760 9), ((3, 1, 0), qLit (-1540) 9), ((5, 0, 0), qLit 385 9)], by decide⟩
private def c6_lit : QMod := ⟨[((0, 0, 2), qLit (-512) 27), ((0, 3, 0), qLit 184 9), ((1, 1, 1), qLit 1664 9), ((2, 2, 0), qLit (-2860) 3), ((3, 0, 1), qLit 45760 27), ((4, 1, 0), qLit (-10010) 9), ((6, 0, 0), qLit 5005 27)], by decide⟩
private def hQM_1_lit : QMod := ⟨[((1, 0, 0), qLit 1 24)], by decide⟩
private def hQM_2_lit : QMod := ⟨[((0, 1, 0), qLit (-1) 2880), ((2, 0, 0), qLit 1 1152)], by decide⟩
private def hQM_3_lit : QMod := ⟨[((0, 0, 1), qLit 1 181440), ((1, 1, 0), qLit (-1) 69120), ((3, 0, 0), qLit 1 82944)], by decide⟩
private def hQM_4_lit : QMod := ⟨[((0, 2, 0), qLit (-1) 23224320), ((1, 0, 1), qLit 1 4354560), ((2, 1, 0), qLit (-1) 3317760), ((4, 0, 0), qLit 1 7962624)], by decide⟩
private def hQM_5_lit : QMod := ⟨[((0, 1, 1), qLit 1 5748019200), ((1, 2, 0), qLit (-1) 557383680), ((2, 0, 1), qLit 1 209018880), ((3, 1, 0), qLit (-1) 238878720), ((5, 0, 0), qLit 1 955514880)], by decide⟩
private def hQM_6_lit : QMod := ⟨[((0, 0, 2), qLit (-1) 1345036492800), ((0, 3, 0), qLit 23 28694111846400), ((1, 1, 1), qLit 1 137952460800), ((2, 2, 0), qLit (-1) 26754416640), ((3, 0, 1), qLit 1 15049359360), ((4, 1, 0), qLit (-1) 22932357120), ((6, 0, 0), qLit 1 137594142720)], by decide⟩

private def psi_1_0 : QMod := QMod.one
private def psi_1_1 : QMod := ⟨[((1, 0, 0), qLit (-1) 24)], by decide⟩
private def psi_1_2 : QMod := ⟨[((0, 1, 0), qLit 1 2880), ((2, 0, 0), qLit 1 1152)], by decide⟩
private def psi_1_3 : QMod := ⟨[((0, 0, 1), qLit (-1) 181440), ((1, 1, 0), qLit (-1) 69120), ((3, 0, 0), qLit (-1) 82944)], by decide⟩
private def psi_1_4 : QMod := ⟨[((0, 2, 0), qLit 19 116121600), ((1, 0, 1), qLit 1 4354560), ((2, 1, 0), qLit 1 3317760), ((4, 0, 0), qLit 1 7962624)], by decide⟩
private def psi_1_5 : QMod := ⟨[((0, 1, 1), qLit (-23) 5748019200), ((1, 2, 0), qLit (-19) 2786918400), ((2, 0, 1), qLit (-1) 209018880), ((3, 1, 0), qLit (-1) 238878720), ((5, 0, 0), qLit (-1) 955514880)], by decide⟩
private def psi_1_6 : QMod := ⟨[((0, 0, 2), qLit 293 9415255449600), ((0, 3, 0), qLit 10181 143470559232000), ((1, 1, 1), qLit 23 137952460800), ((2, 2, 0), qLit 19 133772083200), ((3, 0, 1), qLit 1 15049359360), ((4, 1, 0), qLit 1 22932357120), ((6, 0, 0), qLit 1 137594142720)], by decide⟩
private def psi_2_0 : QMod := QMod.one
private def psi_2_1 : QMod := ⟨[((1, 0, 0), qLit (-1) 12)], by decide⟩
private def psi_2_2 : QMod := ⟨[((0, 1, 0), qLit 1 1440), ((2, 0, 0), qLit 1 288)], by decide⟩
private def psi_2_3 : QMod := ⟨[((0, 0, 1), qLit (-1) 90720), ((1, 1, 0), qLit (-1) 17280), ((3, 0, 0), qLit (-1) 10368)], by decide⟩
private def psi_2_4 : QMod := ⟨[((0, 2, 0), qLit 13 29030400), ((1, 0, 1), qLit 1 1088640), ((2, 1, 0), qLit 1 414720), ((4, 0, 0), qLit 1 497664)], by decide⟩
private def psi_2_5 : QMod := ⟨[((0, 1, 1), qLit (-17) 1437004800), ((1, 2, 0), qLit (-13) 348364800), ((2, 0, 1), qLit (-1) 26127360), ((3, 1, 0), qLit (-1) 14929920), ((5, 0, 0), qLit (-1) 29859840)], by decide⟩
private def psi_2_6 : QMod := ⟨[((0, 0, 2), qLit 109 1176906931200), ((0, 3, 0), qLit 4583 17933819904000), ((1, 1, 1), qLit 17 17244057600), ((2, 2, 0), qLit 13 8360755200), ((3, 0, 1), qLit 1 940584960), ((4, 1, 0), qLit 1 716636160), ((6, 0, 0), qLit 1 2149908480)], by decide⟩
private def psi_4_0 : QMod := QMod.one
private def psi_4_1 : QMod := ⟨[((1, 0, 0), qLit (-1) 6)], by decide⟩
private def psi_4_2 : QMod := ⟨[((0, 1, 0), qLit 1 720), ((2, 0, 0), qLit 1 72)], by decide⟩
private def psi_4_3 : QMod := ⟨[((0, 0, 1), qLit (-1) 45360), ((1, 1, 0), qLit (-1) 4320), ((3, 0, 0), qLit (-1) 1296)], by decide⟩
private def psi_4_4 : QMod := ⟨[((0, 2, 0), qLit 1 725760), ((1, 0, 1), qLit 1 272160), ((2, 1, 0), qLit 1 51840), ((4, 0, 0), qLit 1 31104)], by decide⟩
private def psi_4_5 : QMod := ⟨[((0, 1, 1), qLit (-1) 25660800), ((1, 2, 0), qLit (-1) 4354560), ((2, 0, 1), qLit (-1) 3265920), ((3, 1, 0), qLit (-1) 933120), ((5, 0, 0), qLit (-1) 933120)], by decide⟩
private def psi_4_6 : QMod := ⟨[((0, 0, 2), qLit 361 1176906931200), ((0, 3, 0), qLit 127 112086374400), ((1, 1, 1), qLit 1 153964800), ((2, 2, 0), qLit 1 52254720), ((3, 0, 1), qLit 1 58786560), ((4, 1, 0), qLit 1 22394880), ((6, 0, 0), qLit 1 33592320)], by decide⟩
private def psi_5_0 : QMod := QMod.one
private def psi_5_1 : QMod := ⟨[((1, 0, 0), qLit (-5) 24)], by decide⟩
private def psi_5_2 : QMod := ⟨[((0, 1, 0), qLit 1 576), ((2, 0, 0), qLit 25 1152)], by decide⟩
private def psi_6_0 : QMod := QMod.one
private def psi_6_1 : QMod := ⟨[((1, 0, 0), qLit (-1) 4)], by decide⟩
private def psi_6_2 : QMod := ⟨[((0, 1, 0), qLit 1 480), ((2, 0, 0), qLit 1 32)], by decide⟩
private def psi_6_3 : QMod := ⟨[((0, 0, 1), qLit (-1) 30240), ((1, 1, 0), qLit (-1) 1920), ((3, 0, 0), qLit (-1) 384)], by decide⟩
private def psi_6_4 : QMod := ⟨[((0, 2, 0), qLit 1 358400), ((1, 0, 1), qLit 1 120960), ((2, 1, 0), qLit 1 15360), ((4, 0, 0), qLit 1 6144)], by decide⟩
private def psi_6_5 : QMod := ⟨[((0, 1, 1), qLit (-13) 159667200), ((1, 2, 0), qLit (-1) 1433600), ((2, 0, 1), qLit (-1) 967680), ((3, 1, 0), qLit (-1) 184320), ((5, 0, 0), qLit (-1) 122880)], by decide⟩
private def psi_6_6 : QMod := ⟨[((0, 0, 2), qLit 1 1556755200), ((0, 3, 0), qLit 73 24600576000), ((1, 1, 1), qLit 13 638668800), ((2, 2, 0), qLit 1 11468800), ((3, 0, 1), qLit 1 11612160), ((4, 1, 0), qLit 1 2949120), ((6, 0, 0), qLit 1 2949120)], by decide⟩
private def psi_7_0 : QMod := QMod.one
private def psi_7_1 : QMod := ⟨[((1, 0, 0), qLit (-7) 24)], by decide⟩
private def psi_7_2 : QMod := ⟨[((0, 1, 0), qLit 7 2880), ((2, 0, 0), qLit 49 1152)], by decide⟩
private def psi_7_3 : QMod := ⟨[((0, 0, 1), qLit (-1) 25920), ((1, 1, 0), qLit (-49) 69120), ((3, 0, 0), qLit (-343) 82944)], by decide⟩
private def psi_8_0 : QMod := QMod.one
private def psi_8_1 : QMod := ⟨[((1, 0, 0), qLit (-1) 3)], by decide⟩
private def psi_8_2 : QMod := ⟨[((0, 1, 0), qLit 1 360), ((2, 0, 0), qLit 1 18)], by decide⟩
private def psi_8_3 : QMod := ⟨[((0, 0, 1), qLit (-1) 22680), ((1, 1, 0), qLit (-1) 1080), ((3, 0, 0), qLit (-1) 162)], by decide⟩
private def psi_12_0 : QMod := QMod.one
private def psi_12_1 : QMod := ⟨[((1, 0, 0), qLit (-1) 2)], by decide⟩
private def psi_12_2 : QMod := ⟨[((0, 1, 0), qLit 1 240), ((2, 0, 0), qLit 1 8)], by decide⟩
private def psi_12_3 : QMod := ⟨[((0, 0, 1), qLit (-1) 15120), ((1, 1, 0), qLit (-1) 480), ((3, 0, 0), qLit (-1) 48)], by decide⟩
private def psi_12_4 : QMod := ⟨[((0, 2, 0), qLit 1 100800), ((1, 0, 1), qLit 1 30240), ((2, 1, 0), qLit 1 1920), ((4, 0, 0), qLit 1 384)], by decide⟩
private def psi_12_5 : QMod := ⟨[((0, 1, 1), qLit (-1) 3326400), ((1, 2, 0), qLit (-1) 201600), ((2, 0, 1), qLit (-1) 120960), ((3, 1, 0), qLit (-1) 11520), ((5, 0, 0), qLit (-1) 3840)], by decide⟩
private def psi_12_6 : QMod := ⟨[((0, 0, 2), qLit 311 130767436800), ((0, 3, 0), qLit 9 512512000), ((1, 1, 1), qLit 1 6652800), ((2, 2, 0), qLit 1 806400), ((3, 0, 1), qLit 1 725760), ((4, 1, 0), qLit 1 92160), ((6, 0, 0), qLit 1 46080)], by decide⟩
private def psi_13_6 : QMod := ⟨[((0, 0, 2), qLit 41 14780620800), ((0, 3, 0), qLit 1921 88289574912), ((1, 1, 1), qLit 5239 27590492160), ((2, 2, 0), qLit 226291 133772083200), ((3, 0, 1), qLit 28561 15049359360), ((4, 1, 0), qLit 371293 22932357120), ((6, 0, 0), qLit 4826809 137594142720)], by decide⟩

private theorem cLadder_4_eq : cLadder 4 = c4_lit := by decide
private theorem cLadder_5_eq : cLadder 5 = c5_lit := by
  change QMod.add (QMod.smulQ 8 (QMod.theta (cLadder 4))) (QMod.mul QMod.E2 (cLadder 4)) = c5_lit
  rw [cLadder_4_eq]; decide
private theorem cLadder_6_eq : cLadder 6 = c6_lit := by
  change QMod.add (QMod.smulQ 8 (QMod.theta (cLadder 5))) (QMod.mul QMod.E2 (cLadder 5)) = c6_lit
  rw [cLadder_5_eq]
  have hth : QMod.theta c5_lit = ⟨[((0, 0, 2), qLit (-64) 27), ((0, 3, 0), qLit 23 9), ((1, 1, 1), qLit 200 9), ((2, 2, 0), qLit (-110) 1), ((3, 0, 1), qLit 5060 27), ((4, 1, 0), qLit (-4235) 36), ((6, 0, 0), qLit 1925 108)], by decide⟩ := by decide
  have hm : QMod.mul QMod.E2 c5_lit = ⟨[((1, 1, 1), qLit 64 9), ((2, 2, 0), qLit (-220) 3), ((3, 0, 1), qLit 1760 9), ((4, 1, 0), qLit (-1540) 9), ((6, 0, 0), qLit 385 9)], by decide⟩ := by decide
  rw [hth, hm]; decide

private theorem hQM_1_eq : hQM 1 = hQM_1_lit := by decide
private theorem hQM_2_eq : hQM 2 = hQM_2_lit := by decide
private theorem hQM_3_eq : hQM 3 = hQM_3_lit := by decide
private theorem hQM_4_eq : hQM 4 = hQM_4_lit := by
  unfold hQM; rw [cLadder_4_eq]
  have hc : RatQ.inv (RatQ.ofNat (4 ^ 4 * fact (2 * 4 + 1))) = qLit 1 92897280 := by decide
  rw [hc]; decide
private theorem hQM_5_eq : hQM 5 = hQM_5_lit := by
  unfold hQM; rw [cLadder_5_eq]
  have hc : RatQ.inv (RatQ.ofNat (4 ^ 5 * fact (2 * 5 + 1))) = qLit 1 40874803200 := by decide
  rw [hc]; decide
private theorem hQM_6_eq : hQM 6 = hQM_6_lit := by
  unfold hQM; rw [cLadder_6_eq]
  have hc : RatQ.inv (RatQ.ofNat (4 ^ 6 * fact (2 * 6 + 1))) = qLit 1 25505877196800 := by decide
  rw [hc]; decide

private theorem psiCoeff_1_eq_invUnit (j : Nat) : psiCoeff 1 j = FPS.invUnit hQM j := by
  unfold psiCoeff; exact FPS.pow_one (FPS.invUnit hQM) j
private theorem invUnit_0 : FPS.invUnit hQM 0 = psi_1_0 := FPS.invUnit_zero hQM
private theorem invUnit_1 : FPS.invUnit hQM 1 = psi_1_1 := by
  rw [FPS.invUnit_succ, CommQAlg.finSum_succ, CommQAlg.finSum_zero, CommQAlg.zero_add, invUnit_0, hQM_1_eq]
  decide
private theorem invUnit_2 : FPS.invUnit hQM 2 = psi_1_2 := by
  rw [FPS.invUnit_succ, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_zero, CommQAlg.zero_add, invUnit_0, invUnit_1, hQM_1_eq, hQM_2_eq]
  decide
private theorem invUnit_3 : FPS.invUnit hQM 3 = psi_1_3 := by
  rw [FPS.invUnit_succ, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_zero, CommQAlg.zero_add, invUnit_0, invUnit_1, invUnit_2, hQM_1_eq, hQM_2_eq, hQM_3_eq]
  decide
private theorem invUnit_4 : FPS.invUnit hQM 4 = psi_1_4 := by
  rw [FPS.invUnit_succ, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_zero, CommQAlg.zero_add, invUnit_0, invUnit_1, invUnit_2, invUnit_3, hQM_1_eq, hQM_2_eq, hQM_3_eq, hQM_4_eq]
  decide
private theorem invUnit_5 : FPS.invUnit hQM 5 = psi_1_5 := by
  rw [FPS.invUnit_succ, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_zero, CommQAlg.zero_add, invUnit_0, invUnit_1, invUnit_2, invUnit_3, invUnit_4, hQM_1_eq, hQM_2_eq, hQM_3_eq, hQM_4_eq, hQM_5_eq]
  change QMod.neg (QMod.add (QMod.add (QMod.add (QMod.add (QMod.mul hQM_5_lit psi_1_0) (QMod.mul hQM_4_lit psi_1_1)) (QMod.mul hQM_3_lit psi_1_2)) (QMod.mul hQM_2_lit psi_1_3)) (QMod.mul hQM_1_lit psi_1_4)) = psi_1_5
  have h0 : QMod.mul hQM_5_lit psi_1_0 = hQM_5_lit := QMod.mul_one hQM_5_lit
  have p1 : QMod.mul hQM_4_lit psi_1_1 = ⟨[((1, 2, 0), qLit 1 557383680), ((2, 0, 1), qLit (-1) 104509440), ((3, 1, 0), qLit 1 79626240), ((5, 0, 0), qLit (-1) 191102976)], by decide⟩ := by decide
  have p2 : QMod.mul hQM_3_lit psi_1_2 = ⟨[((0, 1, 1), qLit 1 522547200), ((1, 2, 0), qLit (-1) 199065600), ((2, 0, 1), qLit 1 209018880), ((3, 1, 0), qLit (-1) 119439360), ((5, 0, 0), qLit 1 95551488)], by decide⟩ := by decide
  have p3 : QMod.mul hQM_2_lit psi_1_3 = ⟨[((0, 1, 1), qLit 1 522547200), ((1, 2, 0), qLit 1 199065600), ((2, 0, 1), qLit (-1) 209018880), ((3, 1, 0), qLit (-1) 119439360), ((5, 0, 0), qLit (-1) 95551488)], by decide⟩ := by decide
  have p4 : QMod.mul hQM_1_lit psi_1_4 = ⟨[((1, 2, 0), qLit 19 2786918400), ((2, 0, 1), qLit 1 104509440), ((3, 1, 0), qLit 1 79626240), ((5, 0, 0), qLit 1 191102976)], by decide⟩ := by decide
  rw [h0, p1, p2, p3, p4]
  have s1 : QMod.add (hQM_5_lit) (⟨[((1, 2, 0), qLit 1 557383680), ((2, 0, 1), qLit (-1) 104509440), ((3, 1, 0), qLit 1 79626240), ((5, 0, 0), qLit (-1) 191102976)], by decide⟩) = ⟨[((0, 1, 1), qLit 1 5748019200), ((2, 0, 1), qLit (-1) 209018880), ((3, 1, 0), qLit 1 119439360), ((5, 0, 0), qLit (-1) 238878720)], by decide⟩ := by decide
  rw [s1]
  have s2 : QMod.add (⟨[((0, 1, 1), qLit 1 5748019200), ((2, 0, 1), qLit (-1) 209018880), ((3, 1, 0), qLit 1 119439360), ((5, 0, 0), qLit (-1) 238878720)], by decide⟩) (⟨[((0, 1, 1), qLit 1 522547200), ((1, 2, 0), qLit (-1) 199065600), ((2, 0, 1), qLit 1 209018880), ((3, 1, 0), qLit (-1) 119439360), ((5, 0, 0), qLit 1 95551488)], by decide⟩) = ⟨[((0, 1, 1), qLit 1 479001600), ((1, 2, 0), qLit (-1) 199065600), ((5, 0, 0), qLit 1 159252480)], by decide⟩ := by decide
  rw [s2]
  have s3 : QMod.add (⟨[((0, 1, 1), qLit 1 479001600), ((1, 2, 0), qLit (-1) 199065600), ((5, 0, 0), qLit 1 159252480)], by decide⟩) (⟨[((0, 1, 1), qLit 1 522547200), ((1, 2, 0), qLit 1 199065600), ((2, 0, 1), qLit (-1) 209018880), ((3, 1, 0), qLit (-1) 119439360), ((5, 0, 0), qLit (-1) 95551488)], by decide⟩) = ⟨[((0, 1, 1), qLit 23 5748019200), ((2, 0, 1), qLit (-1) 209018880), ((3, 1, 0), qLit (-1) 119439360), ((5, 0, 0), qLit (-1) 238878720)], by decide⟩ := by decide
  rw [s3]
  have s4 : QMod.add (⟨[((0, 1, 1), qLit 23 5748019200), ((2, 0, 1), qLit (-1) 209018880), ((3, 1, 0), qLit (-1) 119439360), ((5, 0, 0), qLit (-1) 238878720)], by decide⟩) (⟨[((1, 2, 0), qLit 19 2786918400), ((2, 0, 1), qLit 1 104509440), ((3, 1, 0), qLit 1 79626240), ((5, 0, 0), qLit 1 191102976)], by decide⟩) = ⟨[((0, 1, 1), qLit 23 5748019200), ((1, 2, 0), qLit 19 2786918400), ((2, 0, 1), qLit 1 209018880), ((3, 1, 0), qLit 1 238878720), ((5, 0, 0), qLit 1 955514880)], by decide⟩ := by decide
  rw [s4]
  decide
private theorem invUnit_6 : FPS.invUnit hQM 6 = psi_1_6 := by
  rw [FPS.invUnit_succ, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_zero, CommQAlg.zero_add, invUnit_0, invUnit_1, invUnit_2, invUnit_3, invUnit_4, invUnit_5, hQM_1_eq, hQM_2_eq, hQM_3_eq, hQM_4_eq, hQM_5_eq, hQM_6_eq]
  change QMod.neg (QMod.add (QMod.add (QMod.add (QMod.add (QMod.add (QMod.mul hQM_6_lit psi_1_0) (QMod.mul hQM_5_lit psi_1_1)) (QMod.mul hQM_4_lit psi_1_2)) (QMod.mul hQM_3_lit psi_1_3)) (QMod.mul hQM_2_lit psi_1_4)) (QMod.mul hQM_1_lit psi_1_5)) = psi_1_6
  have h0 : QMod.mul hQM_6_lit psi_1_0 = hQM_6_lit := QMod.mul_one hQM_6_lit
  have p1 : QMod.mul hQM_5_lit psi_1_1 = ⟨[((1, 1, 1), qLit (-1) 137952460800), ((2, 2, 0), qLit 1 13377208320), ((3, 0, 1), qLit (-1) 5016453120), ((4, 1, 0), qLit 1 5733089280), ((6, 0, 0), qLit (-1) 22932357120)], by decide⟩ := by decide
  have p2 : QMod.mul hQM_4_lit psi_1_2 = ⟨[((0, 3, 0), qLit (-1) 66886041600), ((1, 1, 1), qLit 1 12541132800), ((2, 2, 0), qLit (-19) 133772083200), ((3, 0, 1), qLit 1 5016453120), ((4, 1, 0), qLit (-1) 4586471424), ((6, 0, 0), qLit 1 9172942848)], by decide⟩ := by decide
  have p3 : QMod.mul hQM_3_lit psi_1_3 = ⟨[((0, 0, 2), qLit (-1) 32920473600), ((2, 2, 0), qLit 1 4777574400), ((3, 0, 1), qLit (-1) 7524679680), ((6, 0, 0), qLit (-1) 6879707136)], by decide⟩ := by decide
  have p4 : QMod.mul hQM_2_lit psi_1_4 = ⟨[((0, 3, 0), qLit (-19) 334430208000), ((1, 1, 1), qLit (-1) 12541132800), ((2, 2, 0), qLit 1 26754416640), ((3, 0, 1), qLit 1 5016453120), ((4, 1, 0), qLit 1 4586471424), ((6, 0, 0), qLit 1 9172942848)], by decide⟩ := by decide
  have p5 : QMod.mul hQM_1_lit psi_1_5 = ⟨[((1, 1, 1), qLit (-23) 137952460800), ((2, 2, 0), qLit (-19) 66886041600), ((3, 0, 1), qLit (-1) 5016453120), ((4, 1, 0), qLit (-1) 5733089280), ((6, 0, 0), qLit (-1) 22932357120)], by decide⟩ := by decide
  rw [h0, p1, p2, p3, p4, p5]
  have s1 : QMod.add (hQM_6_lit) (⟨[((1, 1, 1), qLit (-1) 137952460800), ((2, 2, 0), qLit 1 13377208320), ((3, 0, 1), qLit (-1) 5016453120), ((4, 1, 0), qLit 1 5733089280), ((6, 0, 0), qLit (-1) 22932357120)], by decide⟩) = ⟨[((0, 0, 2), qLit (-1) 1345036492800), ((0, 3, 0), qLit 23 28694111846400), ((2, 2, 0), qLit 1 26754416640), ((3, 0, 1), qLit (-1) 7524679680), ((4, 1, 0), qLit 1 7644119040), ((6, 0, 0), qLit (-1) 27518828544)], by decide⟩ := by decide
  rw [s1]
  have s2 : QMod.add (⟨[((0, 0, 2), qLit (-1) 1345036492800), ((0, 3, 0), qLit 23 28694111846400), ((2, 2, 0), qLit 1 26754416640), ((3, 0, 1), qLit (-1) 7524679680), ((4, 1, 0), qLit 1 7644119040), ((6, 0, 0), qLit (-1) 27518828544)], by decide⟩) (⟨[((0, 3, 0), qLit (-1) 66886041600), ((1, 1, 1), qLit 1 12541132800), ((2, 2, 0), qLit (-19) 133772083200), ((3, 0, 1), qLit 1 5016453120), ((4, 1, 0), qLit (-1) 4586471424), ((6, 0, 0), qLit 1 9172942848)], by decide⟩) = ⟨[((0, 0, 2), qLit (-1) 1345036492800), ((0, 3, 0), qLit (-29) 2049579417600), ((1, 1, 1), qLit 1 12541132800), ((2, 2, 0), qLit (-1) 9555148800), ((3, 0, 1), qLit 1 15049359360), ((4, 1, 0), qLit (-1) 11466178560), ((6, 0, 0), qLit 1 13759414272)], by decide⟩ := by decide
  rw [s2]
  have s3 : QMod.add (⟨[((0, 0, 2), qLit (-1) 1345036492800), ((0, 3, 0), qLit (-29) 2049579417600), ((1, 1, 1), qLit 1 12541132800), ((2, 2, 0), qLit (-1) 9555148800), ((3, 0, 1), qLit 1 15049359360), ((4, 1, 0), qLit (-1) 11466178560), ((6, 0, 0), qLit 1 13759414272)], by decide⟩) (⟨[((0, 0, 2), qLit (-1) 32920473600), ((2, 2, 0), qLit 1 4777574400), ((3, 0, 1), qLit (-1) 7524679680), ((6, 0, 0), qLit (-1) 6879707136)], by decide⟩) = ⟨[((0, 0, 2), qLit (-293) 9415255449600), ((0, 3, 0), qLit (-29) 2049579417600), ((1, 1, 1), qLit 1 12541132800), ((2, 2, 0), qLit 1 9555148800), ((3, 0, 1), qLit (-1) 15049359360), ((4, 1, 0), qLit (-1) 11466178560), ((6, 0, 0), qLit (-1) 13759414272)], by decide⟩ := by decide
  rw [s3]
  have s4 : QMod.add (⟨[((0, 0, 2), qLit (-293) 9415255449600), ((0, 3, 0), qLit (-29) 2049579417600), ((1, 1, 1), qLit 1 12541132800), ((2, 2, 0), qLit 1 9555148800), ((3, 0, 1), qLit (-1) 15049359360), ((4, 1, 0), qLit (-1) 11466178560), ((6, 0, 0), qLit (-1) 13759414272)], by decide⟩) (⟨[((0, 3, 0), qLit (-19) 334430208000), ((1, 1, 1), qLit (-1) 12541132800), ((2, 2, 0), qLit 1 26754416640), ((3, 0, 1), qLit 1 5016453120), ((4, 1, 0), qLit 1 4586471424), ((6, 0, 0), qLit 1 9172942848)], by decide⟩) = ⟨[((0, 0, 2), qLit (-293) 9415255449600), ((0, 3, 0), qLit (-10181) 143470559232000), ((2, 2, 0), qLit 19 133772083200), ((3, 0, 1), qLit 1 7524679680), ((4, 1, 0), qLit 1 7644119040), ((6, 0, 0), qLit 1 27518828544)], by decide⟩ := by decide
  rw [s4]
  have s5 : QMod.add (⟨[((0, 0, 2), qLit (-293) 9415255449600), ((0, 3, 0), qLit (-10181) 143470559232000), ((2, 2, 0), qLit 19 133772083200), ((3, 0, 1), qLit 1 7524679680), ((4, 1, 0), qLit 1 7644119040), ((6, 0, 0), qLit 1 27518828544)], by decide⟩) (⟨[((1, 1, 1), qLit (-23) 137952460800), ((2, 2, 0), qLit (-19) 66886041600), ((3, 0, 1), qLit (-1) 5016453120), ((4, 1, 0), qLit (-1) 5733089280), ((6, 0, 0), qLit (-1) 22932357120)], by decide⟩) = ⟨[((0, 0, 2), qLit (-293) 9415255449600), ((0, 3, 0), qLit (-10181) 143470559232000), ((1, 1, 1), qLit (-23) 137952460800), ((2, 2, 0), qLit (-19) 133772083200), ((3, 0, 1), qLit (-1) 15049359360), ((4, 1, 0), qLit (-1) 22932357120), ((6, 0, 0), qLit (-1) 137594142720)], by decide⟩ := by decide
  rw [s5]
  decide
private theorem psiCoeff_1_0 : psiCoeff 1 0 = psi_1_0 := (psiCoeff_1_eq_invUnit 0).trans invUnit_0
private theorem psiCoeff_1_1 : psiCoeff 1 1 = psi_1_1 := (psiCoeff_1_eq_invUnit 1).trans invUnit_1
private theorem psiCoeff_1_2 : psiCoeff 1 2 = psi_1_2 := (psiCoeff_1_eq_invUnit 2).trans invUnit_2
private theorem psiCoeff_1_3 : psiCoeff 1 3 = psi_1_3 := (psiCoeff_1_eq_invUnit 3).trans invUnit_3
private theorem psiCoeff_1_4 : psiCoeff 1 4 = psi_1_4 := (psiCoeff_1_eq_invUnit 4).trans invUnit_4
private theorem psiCoeff_1_5 : psiCoeff 1 5 = psi_1_5 := (psiCoeff_1_eq_invUnit 5).trans invUnit_5
private theorem psiCoeff_1_6 : psiCoeff 1 6 = psi_1_6 := (psiCoeff_1_eq_invUnit 6).trans invUnit_6

private theorem psiCoeff_2_0 : psiCoeff 2 0 = psi_2_0 := by
  rw [psiCoeff_add 1 1 0, CommQAlg.finSum_succ, CommQAlg.finSum_zero, CommQAlg.zero_add, psiCoeff_1_0]
  decide
private theorem psiCoeff_2_1 : psiCoeff 2 1 = psi_2_1 := by
  rw [psiCoeff_add 1 1 1, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_zero, CommQAlg.zero_add, psiCoeff_1_0, psiCoeff_1_1]
  decide
private theorem psiCoeff_2_2 : psiCoeff 2 2 = psi_2_2 := by
  rw [psiCoeff_add 1 1 2, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_zero, CommQAlg.zero_add, psiCoeff_1_0, psiCoeff_1_1, psiCoeff_1_2]
  decide
private theorem psiCoeff_2_3 : psiCoeff 2 3 = psi_2_3 := by
  rw [psiCoeff_add 1 1 3, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_zero, CommQAlg.zero_add, psiCoeff_1_0, psiCoeff_1_1, psiCoeff_1_2, psiCoeff_1_3]
  decide
private theorem psiCoeff_2_4 : psiCoeff 2 4 = psi_2_4 := by
  rw [psiCoeff_add 1 1 4, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_zero, CommQAlg.zero_add, psiCoeff_1_0, psiCoeff_1_1, psiCoeff_1_2, psiCoeff_1_3, psiCoeff_1_4]
  decide
private theorem psiCoeff_2_5 : psiCoeff 2 5 = psi_2_5 := by
  rw [psiCoeff_add 1 1 5, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_zero, CommQAlg.zero_add, psiCoeff_1_0, psiCoeff_1_1, psiCoeff_1_2, psiCoeff_1_3, psiCoeff_1_4, psiCoeff_1_5]
  change QMod.add (QMod.add (QMod.add (QMod.add (QMod.add (QMod.mul psi_1_0 psi_1_5) (QMod.mul psi_1_1 psi_1_4)) (QMod.mul psi_1_2 psi_1_3)) (QMod.mul psi_1_3 psi_1_2)) (QMod.mul psi_1_4 psi_1_1)) (QMod.mul psi_1_5 psi_1_0) = psi_2_5
  have h0 : QMod.mul psi_1_0 psi_1_5 = psi_1_5 := QMod.one_mul psi_1_5
  have hLast : QMod.mul psi_1_5 psi_1_0 = psi_1_5 := QMod.mul_one psi_1_5
  have p1 : QMod.mul psi_1_1 psi_1_4 = ⟨[((1, 2, 0), qLit (-19) 2786918400), ((2, 0, 1), qLit (-1) 104509440), ((3, 1, 0), qLit (-1) 79626240), ((5, 0, 0), qLit (-1) 191102976)], by decide⟩ := by decide
  have p2 : QMod.mul psi_1_2 psi_1_3 = ⟨[((0, 1, 1), qLit (-1) 522547200), ((1, 2, 0), qLit (-1) 199065600), ((2, 0, 1), qLit (-1) 209018880), ((3, 1, 0), qLit (-1) 59719680), ((5, 0, 0), qLit (-1) 95551488)], by decide⟩ := by decide
  rw [h0, hLast, QMod.mul_comm psi_1_3 psi_1_2, QMod.mul_comm psi_1_4 psi_1_1, p1, p2]
  have s1 : QMod.add (psi_1_5) (⟨[((1, 2, 0), qLit (-19) 2786918400), ((2, 0, 1), qLit (-1) 104509440), ((3, 1, 0), qLit (-1) 79626240), ((5, 0, 0), qLit (-1) 191102976)], by decide⟩) = ⟨[((0, 1, 1), qLit (-23) 5748019200), ((1, 2, 0), qLit (-19) 1393459200), ((2, 0, 1), qLit (-1) 69672960), ((3, 1, 0), qLit (-1) 59719680), ((5, 0, 0), qLit (-1) 159252480)], by decide⟩ := by decide
  rw [s1]
  have s2 : QMod.add (⟨[((0, 1, 1), qLit (-23) 5748019200), ((1, 2, 0), qLit (-19) 1393459200), ((2, 0, 1), qLit (-1) 69672960), ((3, 1, 0), qLit (-1) 59719680), ((5, 0, 0), qLit (-1) 159252480)], by decide⟩) (⟨[((0, 1, 1), qLit (-1) 522547200), ((1, 2, 0), qLit (-1) 199065600), ((2, 0, 1), qLit (-1) 209018880), ((3, 1, 0), qLit (-1) 59719680), ((5, 0, 0), qLit (-1) 95551488)], by decide⟩) = ⟨[((0, 1, 1), qLit (-17) 2874009600), ((1, 2, 0), qLit (-13) 696729600), ((2, 0, 1), qLit (-1) 52254720), ((3, 1, 0), qLit (-1) 29859840), ((5, 0, 0), qLit (-1) 59719680)], by decide⟩ := by decide
  rw [s2]
  have s3 : QMod.add (⟨[((0, 1, 1), qLit (-17) 2874009600), ((1, 2, 0), qLit (-13) 696729600), ((2, 0, 1), qLit (-1) 52254720), ((3, 1, 0), qLit (-1) 29859840), ((5, 0, 0), qLit (-1) 59719680)], by decide⟩) (⟨[((0, 1, 1), qLit (-1) 522547200), ((1, 2, 0), qLit (-1) 199065600), ((2, 0, 1), qLit (-1) 209018880), ((3, 1, 0), qLit (-1) 59719680), ((5, 0, 0), qLit (-1) 95551488)], by decide⟩) = ⟨[((0, 1, 1), qLit (-1) 127733760), ((1, 2, 0), qLit (-11) 464486400), ((2, 0, 1), qLit (-1) 41803776), ((3, 1, 0), qLit (-1) 19906560), ((5, 0, 0), qLit (-13) 477757440)], by decide⟩ := by decide
  rw [s3]
  have s4 : QMod.add (⟨[((0, 1, 1), qLit (-1) 127733760), ((1, 2, 0), qLit (-11) 464486400), ((2, 0, 1), qLit (-1) 41803776), ((3, 1, 0), qLit (-1) 19906560), ((5, 0, 0), qLit (-13) 477757440)], by decide⟩) (⟨[((1, 2, 0), qLit (-19) 2786918400), ((2, 0, 1), qLit (-1) 104509440), ((3, 1, 0), qLit (-1) 79626240), ((5, 0, 0), qLit (-1) 191102976)], by decide⟩) = ⟨[((0, 1, 1), qLit (-1) 127733760), ((1, 2, 0), qLit (-17) 557383680), ((2, 0, 1), qLit (-1) 29859840), ((3, 1, 0), qLit (-1) 15925248), ((5, 0, 0), qLit (-31) 955514880)], by decide⟩ := by decide
  rw [s4]
  decide
private theorem psiCoeff_2_6 : psiCoeff 2 6 = psi_2_6 := by
  rw [psiCoeff_add 1 1 6, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_zero, CommQAlg.zero_add, psiCoeff_1_0, psiCoeff_1_1, psiCoeff_1_2, psiCoeff_1_3, psiCoeff_1_4, psiCoeff_1_5, psiCoeff_1_6]
  change QMod.add (QMod.add (QMod.add (QMod.add (QMod.add (QMod.add (QMod.mul psi_1_0 psi_1_6) (QMod.mul psi_1_1 psi_1_5)) (QMod.mul psi_1_2 psi_1_4)) (QMod.mul psi_1_3 psi_1_3)) (QMod.mul psi_1_4 psi_1_2)) (QMod.mul psi_1_5 psi_1_1)) (QMod.mul psi_1_6 psi_1_0) = psi_2_6
  have h0 : QMod.mul psi_1_0 psi_1_6 = psi_1_6 := QMod.one_mul psi_1_6
  have hLast : QMod.mul psi_1_6 psi_1_0 = psi_1_6 := QMod.mul_one psi_1_6
  have p1 : QMod.mul psi_1_1 psi_1_5 = ⟨[((1, 1, 1), qLit 23 137952460800), ((2, 2, 0), qLit 19 66886041600), ((3, 0, 1), qLit 1 5016453120), ((4, 1, 0), qLit 1 5733089280), ((6, 0, 0), qLit 1 22932357120)], by decide⟩ := by decide
  have p2 : QMod.mul psi_1_2 psi_1_4 = ⟨[((0, 3, 0), qLit 19 334430208000), ((1, 1, 1), qLit 1 12541132800), ((2, 2, 0), qLit 11 44590694400), ((3, 0, 1), qLit 1 5016453120), ((4, 1, 0), qLit 7 22932357120), ((6, 0, 0), qLit 1 9172942848)], by decide⟩ := by decide
  have p3 : QMod.mul psi_1_3 psi_1_3 = ⟨[((0, 0, 2), qLit 1 32920473600), ((1, 1, 1), qLit 1 6270566400), ((2, 2, 0), qLit 1 4777574400), ((3, 0, 1), qLit 1 7524679680), ((4, 1, 0), qLit 1 2866544640), ((6, 0, 0), qLit 1 6879707136)], by decide⟩ := by decide
  rw [h0, hLast, QMod.mul_comm psi_1_4 psi_1_2, QMod.mul_comm psi_1_5 psi_1_1, p1, p2, p3]
  have s1 : QMod.add (psi_1_6) (⟨[((1, 1, 1), qLit 23 137952460800), ((2, 2, 0), qLit 19 66886041600), ((3, 0, 1), qLit 1 5016453120), ((4, 1, 0), qLit 1 5733089280), ((6, 0, 0), qLit 1 22932357120)], by decide⟩) = ⟨[((0, 0, 2), qLit 293 9415255449600), ((0, 3, 0), qLit 10181 143470559232000), ((1, 1, 1), qLit 23 68976230400), ((2, 2, 0), qLit 19 44590694400), ((3, 0, 1), qLit 1 3762339840), ((4, 1, 0), qLit 1 4586471424), ((6, 0, 0), qLit 7 137594142720)], by decide⟩ := by decide
  rw [s1]
  have s2 : QMod.add (⟨[((0, 0, 2), qLit 293 9415255449600), ((0, 3, 0), qLit 10181 143470559232000), ((1, 1, 1), qLit 23 68976230400), ((2, 2, 0), qLit 19 44590694400), ((3, 0, 1), qLit 1 3762339840), ((4, 1, 0), qLit 1 4586471424), ((6, 0, 0), qLit 7 137594142720)], by decide⟩) (⟨[((0, 3, 0), qLit 19 334430208000), ((1, 1, 1), qLit 1 12541132800), ((2, 2, 0), qLit 11 44590694400), ((3, 0, 1), qLit 1 5016453120), ((4, 1, 0), qLit 7 22932357120), ((6, 0, 0), qLit 1 9172942848)], by decide⟩) = ⟨[((0, 0, 2), qLit 293 9415255449600), ((0, 3, 0), qLit 4583 35867639808000), ((1, 1, 1), qLit 19 45984153600), ((2, 2, 0), qLit 1 1486356480), ((3, 0, 1), qLit 1 2149908480), ((4, 1, 0), qLit 1 1911029760), ((6, 0, 0), qLit 11 68797071360)], by decide⟩ := by decide
  rw [s2]
  have s3 : QMod.add (⟨[((0, 0, 2), qLit 293 9415255449600), ((0, 3, 0), qLit 4583 35867639808000), ((1, 1, 1), qLit 19 45984153600), ((2, 2, 0), qLit 1 1486356480), ((3, 0, 1), qLit 1 2149908480), ((4, 1, 0), qLit 1 1911029760), ((6, 0, 0), qLit 11 68797071360)], by decide⟩) (⟨[((0, 0, 2), qLit 1 32920473600), ((1, 1, 1), qLit 1 6270566400), ((2, 2, 0), qLit 1 4777574400), ((3, 0, 1), qLit 1 7524679680), ((4, 1, 0), qLit 1 2866544640), ((6, 0, 0), qLit 1 6879707136)], by decide⟩) = ⟨[((0, 0, 2), qLit 193 3138418483200), ((0, 3, 0), qLit 4583 35867639808000), ((1, 1, 1), qLit 79 137952460800), ((2, 2, 0), qLit 59 66886041600), ((3, 0, 1), qLit 1 1672151040), ((4, 1, 0), qLit 1 1146617856), ((6, 0, 0), qLit 7 22932357120)], by decide⟩ := by decide
  rw [s3]
  have s4 : QMod.add (⟨[((0, 0, 2), qLit 193 3138418483200), ((0, 3, 0), qLit 4583 35867639808000), ((1, 1, 1), qLit 79 137952460800), ((2, 2, 0), qLit 59 66886041600), ((3, 0, 1), qLit 1 1672151040), ((4, 1, 0), qLit 1 1146617856), ((6, 0, 0), qLit 7 22932357120)], by decide⟩) (⟨[((0, 3, 0), qLit 19 334430208000), ((1, 1, 1), qLit 1 12541132800), ((2, 2, 0), qLit 11 44590694400), ((3, 0, 1), qLit 1 5016453120), ((4, 1, 0), qLit 7 22932357120), ((6, 0, 0), qLit 1 9172942848)], by decide⟩) = ⟨[((0, 0, 2), qLit 193 3138418483200), ((0, 3, 0), qLit 26483 143470559232000), ((1, 1, 1), qLit 1 1532805120), ((2, 2, 0), qLit 151 133772083200), ((3, 0, 1), qLit 1 1254113280), ((4, 1, 0), qLit 1 849346560), ((6, 0, 0), qLit 19 45864714240)], by decide⟩ := by decide
  rw [s4]
  have s5 : QMod.add (⟨[((0, 0, 2), qLit 193 3138418483200), ((0, 3, 0), qLit 26483 143470559232000), ((1, 1, 1), qLit 1 1532805120), ((2, 2, 0), qLit 151 133772083200), ((3, 0, 1), qLit 1 1254113280), ((4, 1, 0), qLit 1 849346560), ((6, 0, 0), qLit 19 45864714240)], by decide⟩) (⟨[((1, 1, 1), qLit 23 137952460800), ((2, 2, 0), qLit 19 66886041600), ((3, 0, 1), qLit 1 5016453120), ((4, 1, 0), qLit 1 5733089280), ((6, 0, 0), qLit 1 22932357120)], by decide⟩) = ⟨[((0, 0, 2), qLit 193 3138418483200), ((0, 3, 0), qLit 26483 143470559232000), ((1, 1, 1), qLit 113 137952460800), ((2, 2, 0), qLit 1 707788800), ((3, 0, 1), qLit 1 1003290624), ((4, 1, 0), qLit 31 22932357120), ((6, 0, 0), qLit 7 15288238080)], by decide⟩ := by decide
  rw [s5]
  decide
private theorem psiCoeff_4_0 : psiCoeff 4 0 = psi_4_0 := by
  rw [psiCoeff_add 2 2 0, CommQAlg.finSum_succ, CommQAlg.finSum_zero, CommQAlg.zero_add, psiCoeff_2_0]
  decide
private theorem psiCoeff_4_1 : psiCoeff 4 1 = psi_4_1 := by
  rw [psiCoeff_add 2 2 1, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_zero, CommQAlg.zero_add, psiCoeff_2_0, psiCoeff_2_1]
  decide
private theorem psiCoeff_4_2 : psiCoeff 4 2 = psi_4_2 := by
  rw [psiCoeff_add 2 2 2, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_zero, CommQAlg.zero_add, psiCoeff_2_0, psiCoeff_2_1, psiCoeff_2_2]
  decide
private theorem psiCoeff_4_3 : psiCoeff 4 3 = psi_4_3 := by
  rw [psiCoeff_add 2 2 3, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_zero, CommQAlg.zero_add, psiCoeff_2_0, psiCoeff_2_1, psiCoeff_2_2, psiCoeff_2_3]
  decide
private theorem psiCoeff_4_4 : psiCoeff 4 4 = psi_4_4 := by
  rw [psiCoeff_add 2 2 4, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_zero, CommQAlg.zero_add, psiCoeff_2_0, psiCoeff_2_1, psiCoeff_2_2, psiCoeff_2_3, psiCoeff_2_4]
  decide
private theorem psiCoeff_4_5 : psiCoeff 4 5 = psi_4_5 := by
  rw [psiCoeff_add 2 2 5, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_zero, CommQAlg.zero_add, psiCoeff_2_0, psiCoeff_2_1, psiCoeff_2_2, psiCoeff_2_3, psiCoeff_2_4, psiCoeff_2_5]
  change QMod.add (QMod.add (QMod.add (QMod.add (QMod.add (QMod.mul psi_2_0 psi_2_5) (QMod.mul psi_2_1 psi_2_4)) (QMod.mul psi_2_2 psi_2_3)) (QMod.mul psi_2_3 psi_2_2)) (QMod.mul psi_2_4 psi_2_1)) (QMod.mul psi_2_5 psi_2_0) = psi_4_5
  have h0 : QMod.mul psi_2_0 psi_2_5 = psi_2_5 := QMod.one_mul psi_2_5
  have hLast : QMod.mul psi_2_5 psi_2_0 = psi_2_5 := QMod.mul_one psi_2_5
  have p1 : QMod.mul psi_2_1 psi_2_4 = ⟨[((1, 2, 0), qLit (-13) 348364800), ((2, 0, 1), qLit (-1) 13063680), ((3, 1, 0), qLit (-1) 4976640), ((5, 0, 0), qLit (-1) 5971968)], by decide⟩ := by decide
  have p2 : QMod.mul psi_2_2 psi_2_3 = ⟨[((0, 1, 1), qLit (-1) 130636800), ((1, 2, 0), qLit (-1) 24883200), ((2, 0, 1), qLit (-1) 26127360), ((3, 1, 0), qLit (-1) 3732480), ((5, 0, 0), qLit (-1) 2985984)], by decide⟩ := by decide
  rw [h0, hLast, QMod.mul_comm psi_2_3 psi_2_2, QMod.mul_comm psi_2_4 psi_2_1, p1, p2]
  have s1 : QMod.add (psi_2_5) (⟨[((1, 2, 0), qLit (-13) 348364800), ((2, 0, 1), qLit (-1) 13063680), ((3, 1, 0), qLit (-1) 4976640), ((5, 0, 0), qLit (-1) 5971968)], by decide⟩) = ⟨[((0, 1, 1), qLit (-17) 1437004800), ((1, 2, 0), qLit (-13) 174182400), ((2, 0, 1), qLit (-1) 8709120), ((3, 1, 0), qLit (-1) 3732480), ((5, 0, 0), qLit (-1) 4976640)], by decide⟩ := by decide
  rw [s1]
  have s2 : QMod.add (⟨[((0, 1, 1), qLit (-17) 1437004800), ((1, 2, 0), qLit (-13) 174182400), ((2, 0, 1), qLit (-1) 8709120), ((3, 1, 0), qLit (-1) 3732480), ((5, 0, 0), qLit (-1) 4976640)], by decide⟩) (⟨[((0, 1, 1), qLit (-1) 130636800), ((1, 2, 0), qLit (-1) 24883200), ((2, 0, 1), qLit (-1) 26127360), ((3, 1, 0), qLit (-1) 3732480), ((5, 0, 0), qLit (-1) 2985984)], by decide⟩) = ⟨[((0, 1, 1), qLit (-1) 51321600), ((1, 2, 0), qLit (-1) 8709120), ((2, 0, 1), qLit (-1) 6531840), ((3, 1, 0), qLit (-1) 1866240), ((5, 0, 0), qLit (-1) 1866240)], by decide⟩ := by decide
  rw [s2]
  have s3 : QMod.add (⟨[((0, 1, 1), qLit (-1) 51321600), ((1, 2, 0), qLit (-1) 8709120), ((2, 0, 1), qLit (-1) 6531840), ((3, 1, 0), qLit (-1) 1866240), ((5, 0, 0), qLit (-1) 1866240)], by decide⟩) (⟨[((0, 1, 1), qLit (-1) 130636800), ((1, 2, 0), qLit (-1) 24883200), ((2, 0, 1), qLit (-1) 26127360), ((3, 1, 0), qLit (-1) 3732480), ((5, 0, 0), qLit (-1) 2985984)], by decide⟩) = ⟨[((0, 1, 1), qLit (-13) 479001600), ((1, 2, 0), qLit (-1) 6451200), ((2, 0, 1), qLit (-1) 5225472), ((3, 1, 0), qLit (-1) 1244160), ((5, 0, 0), qLit (-13) 14929920)], by decide⟩ := by decide
  rw [s3]
  have s4 : QMod.add (⟨[((0, 1, 1), qLit (-13) 479001600), ((1, 2, 0), qLit (-1) 6451200), ((2, 0, 1), qLit (-1) 5225472), ((3, 1, 0), qLit (-1) 1244160), ((5, 0, 0), qLit (-13) 14929920)], by decide⟩) (⟨[((1, 2, 0), qLit (-13) 348364800), ((2, 0, 1), qLit (-1) 13063680), ((3, 1, 0), qLit (-1) 4976640), ((5, 0, 0), qLit (-1) 5971968)], by decide⟩) = ⟨[((0, 1, 1), qLit (-13) 479001600), ((1, 2, 0), qLit (-67) 348364800), ((2, 0, 1), qLit (-1) 3732480), ((3, 1, 0), qLit (-1) 995328), ((5, 0, 0), qLit (-31) 29859840)], by decide⟩ := by decide
  rw [s4]
  decide
private theorem psiCoeff_4_6 : psiCoeff 4 6 = psi_4_6 := by
  rw [psiCoeff_add 2 2 6, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_zero, CommQAlg.zero_add, psiCoeff_2_0, psiCoeff_2_1, psiCoeff_2_2, psiCoeff_2_3, psiCoeff_2_4, psiCoeff_2_5, psiCoeff_2_6]
  change QMod.add (QMod.add (QMod.add (QMod.add (QMod.add (QMod.add (QMod.mul psi_2_0 psi_2_6) (QMod.mul psi_2_1 psi_2_5)) (QMod.mul psi_2_2 psi_2_4)) (QMod.mul psi_2_3 psi_2_3)) (QMod.mul psi_2_4 psi_2_2)) (QMod.mul psi_2_5 psi_2_1)) (QMod.mul psi_2_6 psi_2_0) = psi_4_6
  have h0 : QMod.mul psi_2_0 psi_2_6 = psi_2_6 := QMod.one_mul psi_2_6
  have hLast : QMod.mul psi_2_6 psi_2_0 = psi_2_6 := QMod.mul_one psi_2_6
  have p1 : QMod.mul psi_2_1 psi_2_5 = ⟨[((1, 1, 1), qLit 17 17244057600), ((2, 2, 0), qLit 13 4180377600), ((3, 0, 1), qLit 1 313528320), ((4, 1, 0), qLit 1 179159040), ((6, 0, 0), qLit 1 358318080)], by decide⟩ := by decide
  have p2 : QMod.mul psi_2_2 psi_2_4 = ⟨[((0, 3, 0), qLit 13 41803776000), ((1, 1, 1), qLit 1 1567641600), ((2, 2, 0), qLit 1 309657600), ((3, 0, 1), qLit 1 313528320), ((4, 1, 0), qLit 7 716636160), ((6, 0, 0), qLit 1 143327232)], by decide⟩ := by decide
  have p3 : QMod.mul psi_2_3 psi_2_3 = ⟨[((0, 0, 2), qLit 1 8230118400), ((1, 1, 1), qLit 1 783820800), ((2, 2, 0), qLit 1 298598400), ((3, 0, 1), qLit 1 470292480), ((4, 1, 0), qLit 1 89579520), ((6, 0, 0), qLit 1 107495424)], by decide⟩ := by decide
  rw [h0, hLast, QMod.mul_comm psi_2_4 psi_2_2, QMod.mul_comm psi_2_5 psi_2_1, p1, p2, p3]
  have s1 : QMod.add (psi_2_6) (⟨[((1, 1, 1), qLit 17 17244057600), ((2, 2, 0), qLit 13 4180377600), ((3, 0, 1), qLit 1 313528320), ((4, 1, 0), qLit 1 179159040), ((6, 0, 0), qLit 1 358318080)], by decide⟩) = ⟨[((0, 0, 2), qLit 109 1176906931200), ((0, 3, 0), qLit 4583 17933819904000), ((1, 1, 1), qLit 17 8622028800), ((2, 2, 0), qLit 13 2786918400), ((3, 0, 1), qLit 1 235146240), ((4, 1, 0), qLit 1 143327232), ((6, 0, 0), qLit 7 2149908480)], by decide⟩ := by decide
  rw [s1]
  have s2 : QMod.add (⟨[((0, 0, 2), qLit 109 1176906931200), ((0, 3, 0), qLit 4583 17933819904000), ((1, 1, 1), qLit 17 8622028800), ((2, 2, 0), qLit 13 2786918400), ((3, 0, 1), qLit 1 235146240), ((4, 1, 0), qLit 1 143327232), ((6, 0, 0), qLit 7 2149908480)], by decide⟩) (⟨[((0, 3, 0), qLit 13 41803776000), ((1, 1, 1), qLit 1 1567641600), ((2, 2, 0), qLit 1 309657600), ((3, 0, 1), qLit 1 313528320), ((4, 1, 0), qLit 7 716636160), ((6, 0, 0), qLit 1 143327232)], by decide⟩) = ⟨[((0, 0, 2), qLit 109 1176906931200), ((0, 3, 0), qLit 127 224172748800), ((1, 1, 1), qLit 1 383201280), ((2, 2, 0), qLit 11 1393459200), ((3, 0, 1), qLit 1 134369280), ((4, 1, 0), qLit 1 59719680), ((6, 0, 0), qLit 11 1074954240)], by decide⟩ := by decide
  rw [s2]
  have s3 : QMod.add (⟨[((0, 0, 2), qLit 109 1176906931200), ((0, 3, 0), qLit 127 224172748800), ((1, 1, 1), qLit 1 383201280), ((2, 2, 0), qLit 11 1393459200), ((3, 0, 1), qLit 1 134369280), ((4, 1, 0), qLit 1 59719680), ((6, 0, 0), qLit 11 1074954240)], by decide⟩) (⟨[((0, 0, 2), qLit 1 8230118400), ((1, 1, 1), qLit 1 783820800), ((2, 2, 0), qLit 1 298598400), ((3, 0, 1), qLit 1 470292480), ((4, 1, 0), qLit 1 89579520), ((6, 0, 0), qLit 1 107495424)], by decide⟩) = ⟨[((0, 0, 2), qLit 1 4670265600), ((0, 3, 0), qLit 127 224172748800), ((1, 1, 1), qLit 67 17244057600), ((2, 2, 0), qLit 47 4180377600), ((3, 0, 1), qLit 1 104509440), ((4, 1, 0), qLit 1 35831808), ((6, 0, 0), qLit 7 358318080)], by decide⟩ := by decide
  rw [s3]
  have s4 : QMod.add (⟨[((0, 0, 2), qLit 1 4670265600), ((0, 3, 0), qLit 127 224172748800), ((1, 1, 1), qLit 67 17244057600), ((2, 2, 0), qLit 47 4180377600), ((3, 0, 1), qLit 1 104509440), ((4, 1, 0), qLit 1 35831808), ((6, 0, 0), qLit 7 358318080)], by decide⟩) (⟨[((0, 3, 0), qLit 13 41803776000), ((1, 1, 1), qLit 1 1567641600), ((2, 2, 0), qLit 1 309657600), ((3, 0, 1), qLit 1 313528320), ((4, 1, 0), qLit 7 716636160), ((6, 0, 0), qLit 1 143327232)], by decide⟩) = ⟨[((0, 0, 2), qLit 1 4670265600), ((0, 3, 0), qLit 15737 17933819904000), ((1, 1, 1), qLit 13 2874009600), ((2, 2, 0), qLit 121 8360755200), ((3, 0, 1), qLit 1 78382080), ((4, 1, 0), qLit 1 26542080), ((6, 0, 0), qLit 19 716636160)], by decide⟩ := by decide
  rw [s4]
  have s5 : QMod.add (⟨[((0, 0, 2), qLit 1 4670265600), ((0, 3, 0), qLit 15737 17933819904000), ((1, 1, 1), qLit 13 2874009600), ((2, 2, 0), qLit 121 8360755200), ((3, 0, 1), qLit 1 78382080), ((4, 1, 0), qLit 1 26542080), ((6, 0, 0), qLit 19 716636160)], by decide⟩) (⟨[((1, 1, 1), qLit 17 17244057600), ((2, 2, 0), qLit 13 4180377600), ((3, 0, 1), qLit 1 313528320), ((4, 1, 0), qLit 1 179159040), ((6, 0, 0), qLit 1 358318080)], by decide⟩) = ⟨[((0, 0, 2), qLit 1 4670265600), ((0, 3, 0), qLit 15737 17933819904000), ((1, 1, 1), qLit 19 3448811520), ((2, 2, 0), qLit 7 398131200), ((3, 0, 1), qLit 1 62705664), ((4, 1, 0), qLit 31 716636160), ((6, 0, 0), qLit 7 238878720)], by decide⟩ := by decide
  rw [s5]
  decide
private theorem psiCoeff_5_0 : psiCoeff 5 0 = psi_5_0 := by
  rw [psiCoeff_add 4 1 0, CommQAlg.finSum_succ, CommQAlg.finSum_zero, CommQAlg.zero_add, psiCoeff_4_0, psiCoeff_1_0]
  decide
private theorem psiCoeff_5_1 : psiCoeff 5 1 = psi_5_1 := by
  rw [psiCoeff_add 4 1 1, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_zero, CommQAlg.zero_add, psiCoeff_4_0, psiCoeff_4_1, psiCoeff_1_0, psiCoeff_1_1]
  decide
private theorem psiCoeff_5_2 : psiCoeff 5 2 = psi_5_2 := by
  rw [psiCoeff_add 4 1 2, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_zero, CommQAlg.zero_add, psiCoeff_4_0, psiCoeff_4_1, psiCoeff_4_2, psiCoeff_1_0, psiCoeff_1_1, psiCoeff_1_2]
  decide
private theorem psiCoeff_6_0 : psiCoeff 6 0 = psi_6_0 := by
  rw [psiCoeff_add 4 2 0, CommQAlg.finSum_succ, CommQAlg.finSum_zero, CommQAlg.zero_add, psiCoeff_4_0, psiCoeff_2_0]
  decide
private theorem psiCoeff_6_1 : psiCoeff 6 1 = psi_6_1 := by
  rw [psiCoeff_add 4 2 1, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_zero, CommQAlg.zero_add, psiCoeff_4_0, psiCoeff_4_1, psiCoeff_2_0, psiCoeff_2_1]
  decide
private theorem psiCoeff_6_2 : psiCoeff 6 2 = psi_6_2 := by
  rw [psiCoeff_add 4 2 2, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_zero, CommQAlg.zero_add, psiCoeff_4_0, psiCoeff_4_1, psiCoeff_4_2, psiCoeff_2_0, psiCoeff_2_1, psiCoeff_2_2]
  decide
private theorem psiCoeff_6_3 : psiCoeff 6 3 = psi_6_3 := by
  rw [psiCoeff_add 4 2 3, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_zero, CommQAlg.zero_add, psiCoeff_4_0, psiCoeff_4_1, psiCoeff_4_2, psiCoeff_4_3, psiCoeff_2_0, psiCoeff_2_1, psiCoeff_2_2, psiCoeff_2_3]
  decide
private theorem psiCoeff_6_4 : psiCoeff 6 4 = psi_6_4 := by
  rw [psiCoeff_add 4 2 4, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_zero, CommQAlg.zero_add, psiCoeff_4_0, psiCoeff_4_1, psiCoeff_4_2, psiCoeff_4_3, psiCoeff_4_4, psiCoeff_2_0, psiCoeff_2_1, psiCoeff_2_2, psiCoeff_2_3, psiCoeff_2_4]
  decide
private theorem psiCoeff_6_5 : psiCoeff 6 5 = psi_6_5 := by
  rw [psiCoeff_add 4 2 5, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_zero, CommQAlg.zero_add, psiCoeff_4_0, psiCoeff_4_1, psiCoeff_4_2, psiCoeff_4_3, psiCoeff_4_4, psiCoeff_4_5, psiCoeff_2_0, psiCoeff_2_1, psiCoeff_2_2, psiCoeff_2_3, psiCoeff_2_4, psiCoeff_2_5]
  change QMod.add (QMod.add (QMod.add (QMod.add (QMod.add (QMod.mul psi_4_0 psi_2_5) (QMod.mul psi_4_1 psi_2_4)) (QMod.mul psi_4_2 psi_2_3)) (QMod.mul psi_4_3 psi_2_2)) (QMod.mul psi_4_4 psi_2_1)) (QMod.mul psi_4_5 psi_2_0) = psi_6_5
  have h0 : QMod.mul psi_4_0 psi_2_5 = psi_2_5 := QMod.one_mul psi_2_5
  have hLast : QMod.mul psi_4_5 psi_2_0 = psi_4_5 := QMod.mul_one psi_4_5
  have p1 : QMod.mul psi_4_1 psi_2_4 = ⟨[((1, 2, 0), qLit (-13) 174182400), ((2, 0, 1), qLit (-1) 6531840), ((3, 1, 0), qLit (-1) 2488320), ((5, 0, 0), qLit (-1) 2985984)], by decide⟩ := by decide
  have p2 : QMod.mul psi_4_2 psi_2_3 = ⟨[((0, 1, 1), qLit (-1) 65318400), ((1, 2, 0), qLit (-1) 12441600), ((2, 0, 1), qLit (-1) 6531840), ((3, 1, 0), qLit (-7) 7464960), ((5, 0, 0), qLit (-1) 746496)], by decide⟩ := by decide
  have p3 : QMod.mul psi_4_3 psi_2_2 = ⟨[((0, 1, 1), qLit (-1) 65318400), ((1, 2, 0), qLit (-1) 6220800), ((2, 0, 1), qLit (-1) 13063680), ((3, 1, 0), qLit (-1) 746496), ((5, 0, 0), qLit (-1) 373248)], by decide⟩ := by decide
  have p4 : QMod.mul psi_4_4 psi_2_1 = ⟨[((1, 2, 0), qLit (-1) 8709120), ((2, 0, 1), qLit (-1) 3265920), ((3, 1, 0), qLit (-1) 622080), ((5, 0, 0), qLit (-1) 373248)], by decide⟩ := by decide
  rw [h0, hLast, p1, p2, p3, p4]
  have s1 : QMod.add (psi_2_5) (⟨[((1, 2, 0), qLit (-13) 174182400), ((2, 0, 1), qLit (-1) 6531840), ((3, 1, 0), qLit (-1) 2488320), ((5, 0, 0), qLit (-1) 2985984)], by decide⟩) = ⟨[((0, 1, 1), qLit (-17) 1437004800), ((1, 2, 0), qLit (-13) 116121600), ((2, 0, 1), qLit (-1) 5225472), ((3, 1, 0), qLit (-7) 14929920), ((5, 0, 0), qLit (-11) 29859840)], by decide⟩ := by decide
  rw [s1]
  have s2 : QMod.add (⟨[((0, 1, 1), qLit (-17) 1437004800), ((1, 2, 0), qLit (-13) 116121600), ((2, 0, 1), qLit (-1) 5225472), ((3, 1, 0), qLit (-7) 14929920), ((5, 0, 0), qLit (-11) 29859840)], by decide⟩) (⟨[((0, 1, 1), qLit (-1) 65318400), ((1, 2, 0), qLit (-1) 12441600), ((2, 0, 1), qLit (-1) 6531840), ((3, 1, 0), qLit (-7) 7464960), ((5, 0, 0), qLit (-1) 746496)], by decide⟩) = ⟨[((0, 1, 1), qLit (-13) 479001600), ((1, 2, 0), qLit (-67) 348364800), ((2, 0, 1), qLit (-1) 2903040), ((3, 1, 0), qLit (-7) 4976640), ((5, 0, 0), qLit (-17) 9953280)], by decide⟩ := by decide
  rw [s2]
  have s3 : QMod.add (⟨[((0, 1, 1), qLit (-13) 479001600), ((1, 2, 0), qLit (-67) 348364800), ((2, 0, 1), qLit (-1) 2903040), ((3, 1, 0), qLit (-7) 4976640), ((5, 0, 0), qLit (-17) 9953280)], by decide⟩) (⟨[((0, 1, 1), qLit (-1) 65318400), ((1, 2, 0), qLit (-1) 6220800), ((2, 0, 1), qLit (-1) 13063680), ((3, 1, 0), qLit (-1) 746496), ((5, 0, 0), qLit (-1) 373248)], by decide⟩) = ⟨[((0, 1, 1), qLit (-61) 1437004800), ((1, 2, 0), qLit (-41) 116121600), ((2, 0, 1), qLit (-11) 26127360), ((3, 1, 0), qLit (-41) 14929920), ((5, 0, 0), qLit (-131) 29859840)], by decide⟩ := by decide
  rw [s3]
  have s4 : QMod.add (⟨[((0, 1, 1), qLit (-61) 1437004800), ((1, 2, 0), qLit (-41) 116121600), ((2, 0, 1), qLit (-11) 26127360), ((3, 1, 0), qLit (-41) 14929920), ((5, 0, 0), qLit (-131) 29859840)], by decide⟩) (⟨[((1, 2, 0), qLit (-1) 8709120), ((2, 0, 1), qLit (-1) 3265920), ((3, 1, 0), qLit (-1) 622080), ((5, 0, 0), qLit (-1) 373248)], by decide⟩) = ⟨[((0, 1, 1), qLit (-61) 1437004800), ((1, 2, 0), qLit (-163) 348364800), ((2, 0, 1), qLit (-19) 26127360), ((3, 1, 0), qLit (-13) 2985984), ((5, 0, 0), qLit (-211) 29859840)], by decide⟩ := by decide
  rw [s4]
  decide
private theorem psiCoeff_6_6 : psiCoeff 6 6 = psi_6_6 := by
  rw [psiCoeff_add 4 2 6, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_zero, CommQAlg.zero_add, psiCoeff_4_0, psiCoeff_4_1, psiCoeff_4_2, psiCoeff_4_3, psiCoeff_4_4, psiCoeff_4_5, psiCoeff_4_6, psiCoeff_2_0, psiCoeff_2_1, psiCoeff_2_2, psiCoeff_2_3, psiCoeff_2_4, psiCoeff_2_5, psiCoeff_2_6]
  change QMod.add (QMod.add (QMod.add (QMod.add (QMod.add (QMod.add (QMod.mul psi_4_0 psi_2_6) (QMod.mul psi_4_1 psi_2_5)) (QMod.mul psi_4_2 psi_2_4)) (QMod.mul psi_4_3 psi_2_3)) (QMod.mul psi_4_4 psi_2_2)) (QMod.mul psi_4_5 psi_2_1)) (QMod.mul psi_4_6 psi_2_0) = psi_6_6
  have h0 : QMod.mul psi_4_0 psi_2_6 = psi_2_6 := QMod.one_mul psi_2_6
  have hLast : QMod.mul psi_4_6 psi_2_0 = psi_4_6 := QMod.mul_one psi_4_6
  have p1 : QMod.mul psi_4_1 psi_2_5 = ⟨[((1, 1, 1), qLit 17 8622028800), ((2, 2, 0), qLit 13 2090188800), ((3, 0, 1), qLit 1 156764160), ((4, 1, 0), qLit 1 89579520), ((6, 0, 0), qLit 1 179159040)], by decide⟩ := by decide
  have p2 : QMod.mul psi_4_2 psi_2_4 = ⟨[((0, 3, 0), qLit 13 20901888000), ((1, 1, 1), qLit 1 783820800), ((2, 2, 0), qLit 1 104509440), ((3, 0, 1), qLit 1 78382080), ((4, 1, 0), qLit 13 358318080), ((6, 0, 0), qLit 1 35831808)], by decide⟩ := by decide
  have p3 : QMod.mul psi_4_3 psi_2_3 = ⟨[((0, 0, 2), qLit 1 4115059200), ((1, 1, 1), qLit 1 261273600), ((2, 2, 0), qLit 1 74649600), ((3, 0, 1), qLit 1 94058496), ((4, 1, 0), qLit 1 14929920), ((6, 0, 0), qLit 1 13436928)], by decide⟩ := by decide
  have p4 : QMod.mul psi_4_4 psi_2_2 = ⟨[((0, 3, 0), qLit 1 1045094400), ((1, 1, 1), qLit 1 391910400), ((2, 2, 0), qLit 19 1045094400), ((3, 0, 1), qLit 1 78382080), ((4, 1, 0), qLit 1 11197440), ((6, 0, 0), qLit 1 8957952)], by decide⟩ := by decide
  have p5 : QMod.mul psi_4_5 psi_2_1 = ⟨[((1, 1, 1), qLit 1 307929600), ((2, 2, 0), qLit 1 52254720), ((3, 0, 1), qLit 1 39191040), ((4, 1, 0), qLit 1 11197440), ((6, 0, 0), qLit 1 11197440)], by decide⟩ := by decide
  rw [h0, hLast, p1, p2, p3, p4, p5]
  have s1 : QMod.add (psi_2_6) (⟨[((1, 1, 1), qLit 17 8622028800), ((2, 2, 0), qLit 13 2090188800), ((3, 0, 1), qLit 1 156764160), ((4, 1, 0), qLit 1 89579520), ((6, 0, 0), qLit 1 179159040)], by decide⟩) = ⟨[((0, 0, 2), qLit 109 1176906931200), ((0, 3, 0), qLit 4583 17933819904000), ((1, 1, 1), qLit 17 5748019200), ((2, 2, 0), qLit 13 1672151040), ((3, 0, 1), qLit 1 134369280), ((4, 1, 0), qLit 1 79626240), ((6, 0, 0), qLit 13 2149908480)], by decide⟩ := by decide
  rw [s1]
  have s2 : QMod.add (⟨[((0, 0, 2), qLit 109 1176906931200), ((0, 3, 0), qLit 4583 17933819904000), ((1, 1, 1), qLit 17 5748019200), ((2, 2, 0), qLit 13 1672151040), ((3, 0, 1), qLit 1 134369280), ((4, 1, 0), qLit 1 79626240), ((6, 0, 0), qLit 13 2149908480)], by decide⟩) (⟨[((0, 3, 0), qLit 13 20901888000), ((1, 1, 1), qLit 1 783820800), ((2, 2, 0), qLit 1 104509440), ((3, 0, 1), qLit 1 78382080), ((4, 1, 0), qLit 13 358318080), ((6, 0, 0), qLit 1 35831808)], by decide⟩) = ⟨[((0, 0, 2), qLit 109 1176906931200), ((0, 3, 0), qLit 15737 17933819904000), ((1, 1, 1), qLit 73 17244057600), ((2, 2, 0), qLit 29 1672151040), ((3, 0, 1), qLit 19 940584960), ((4, 1, 0), qLit 7 143327232), ((6, 0, 0), qLit 73 2149908480)], by decide⟩ := by decide
  rw [s2]
  have s3 : QMod.add (⟨[((0, 0, 2), qLit 109 1176906931200), ((0, 3, 0), qLit 15737 17933819904000), ((1, 1, 1), qLit 73 17244057600), ((2, 2, 0), qLit 29 1672151040), ((3, 0, 1), qLit 19 940584960), ((4, 1, 0), qLit 7 143327232), ((6, 0, 0), qLit 73 2149908480)], by decide⟩) (⟨[((0, 0, 2), qLit 1 4115059200), ((1, 1, 1), qLit 1 261273600), ((2, 2, 0), qLit 1 74649600), ((3, 0, 1), qLit 1 94058496), ((4, 1, 0), qLit 1 14929920), ((6, 0, 0), qLit 1 13436928)], by decide⟩) = ⟨[((0, 0, 2), qLit 79 235381386240), ((0, 3, 0), qLit 15737 17933819904000), ((1, 1, 1), qLit 139 17244057600), ((2, 2, 0), qLit 257 8360755200), ((3, 0, 1), qLit 29 940584960), ((4, 1, 0), qLit 83 716636160), ((6, 0, 0), qLit 233 2149908480)], by decide⟩ := by decide
  rw [s3]
  have s4 : QMod.add (⟨[((0, 0, 2), qLit 79 235381386240), ((0, 3, 0), qLit 15737 17933819904000), ((1, 1, 1), qLit 139 17244057600), ((2, 2, 0), qLit 257 8360755200), ((3, 0, 1), qLit 29 940584960), ((4, 1, 0), qLit 83 716636160), ((6, 0, 0), qLit 233 2149908480)], by decide⟩) (⟨[((0, 3, 0), qLit 1 1045094400), ((1, 1, 1), qLit 1 391910400), ((2, 2, 0), qLit 19 1045094400), ((3, 0, 1), qLit 1 78382080), ((4, 1, 0), qLit 1 11197440), ((6, 0, 0), qLit 1 8957952)], by decide⟩) = ⟨[((0, 0, 2), qLit 79 235381386240), ((0, 3, 0), qLit 32897 17933819904000), ((1, 1, 1), qLit 61 5748019200), ((2, 2, 0), qLit 409 8360755200), ((3, 0, 1), qLit 41 940584960), ((4, 1, 0), qLit 49 238878720), ((6, 0, 0), qLit 473 2149908480)], by decide⟩ := by decide
  rw [s4]
  have s5 : QMod.add (⟨[((0, 0, 2), qLit 79 235381386240), ((0, 3, 0), qLit 32897 17933819904000), ((1, 1, 1), qLit 61 5748019200), ((2, 2, 0), qLit 409 8360755200), ((3, 0, 1), qLit 41 940584960), ((4, 1, 0), qLit 49 238878720), ((6, 0, 0), qLit 473 2149908480)], by decide⟩) (⟨[((1, 1, 1), qLit 1 307929600), ((2, 2, 0), qLit 1 52254720), ((3, 0, 1), qLit 1 39191040), ((4, 1, 0), qLit 1 11197440), ((6, 0, 0), qLit 1 11197440)], by decide⟩) = ⟨[((0, 0, 2), qLit 79 235381386240), ((0, 3, 0), qLit 32897 17933819904000), ((1, 1, 1), qLit 239 17244057600), ((2, 2, 0), qLit 569 8360755200), ((3, 0, 1), qLit 13 188116992), ((4, 1, 0), qLit 211 716636160), ((6, 0, 0), qLit 133 429981696)], by decide⟩ := by decide
  rw [s5]
  decide
private theorem psiCoeff_7_0 : psiCoeff 7 0 = psi_7_0 := by
  rw [psiCoeff_add 6 1 0, CommQAlg.finSum_succ, CommQAlg.finSum_zero, CommQAlg.zero_add, psiCoeff_6_0, psiCoeff_1_0]
  decide
private theorem psiCoeff_7_1 : psiCoeff 7 1 = psi_7_1 := by
  rw [psiCoeff_add 6 1 1, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_zero, CommQAlg.zero_add, psiCoeff_6_0, psiCoeff_6_1, psiCoeff_1_0, psiCoeff_1_1]
  decide
private theorem psiCoeff_7_2 : psiCoeff 7 2 = psi_7_2 := by
  rw [psiCoeff_add 6 1 2, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_zero, CommQAlg.zero_add, psiCoeff_6_0, psiCoeff_6_1, psiCoeff_6_2, psiCoeff_1_0, psiCoeff_1_1, psiCoeff_1_2]
  decide
private theorem psiCoeff_7_3 : psiCoeff 7 3 = psi_7_3 := by
  rw [psiCoeff_add 6 1 3, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_zero, CommQAlg.zero_add, psiCoeff_6_0, psiCoeff_6_1, psiCoeff_6_2, psiCoeff_6_3, psiCoeff_1_0, psiCoeff_1_1, psiCoeff_1_2, psiCoeff_1_3]
  decide
private theorem psiCoeff_8_0 : psiCoeff 8 0 = psi_8_0 := by
  rw [psiCoeff_add 4 4 0, CommQAlg.finSum_succ, CommQAlg.finSum_zero, CommQAlg.zero_add, psiCoeff_4_0]
  decide
private theorem psiCoeff_8_1 : psiCoeff 8 1 = psi_8_1 := by
  rw [psiCoeff_add 4 4 1, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_zero, CommQAlg.zero_add, psiCoeff_4_0, psiCoeff_4_1]
  decide
private theorem psiCoeff_8_2 : psiCoeff 8 2 = psi_8_2 := by
  rw [psiCoeff_add 4 4 2, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_zero, CommQAlg.zero_add, psiCoeff_4_0, psiCoeff_4_1, psiCoeff_4_2]
  decide
private theorem psiCoeff_8_3 : psiCoeff 8 3 = psi_8_3 := by
  rw [psiCoeff_add 4 4 3, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_zero, CommQAlg.zero_add, psiCoeff_4_0, psiCoeff_4_1, psiCoeff_4_2, psiCoeff_4_3]
  decide
private theorem psiCoeff_12_0 : psiCoeff 12 0 = psi_12_0 := by
  rw [psiCoeff_add 6 6 0, CommQAlg.finSum_succ, CommQAlg.finSum_zero, CommQAlg.zero_add, psiCoeff_6_0]
  decide
private theorem psiCoeff_12_1 : psiCoeff 12 1 = psi_12_1 := by
  rw [psiCoeff_add 6 6 1, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_zero, CommQAlg.zero_add, psiCoeff_6_0, psiCoeff_6_1]
  decide
private theorem psiCoeff_12_2 : psiCoeff 12 2 = psi_12_2 := by
  rw [psiCoeff_add 6 6 2, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_zero, CommQAlg.zero_add, psiCoeff_6_0, psiCoeff_6_1, psiCoeff_6_2]
  decide
private theorem psiCoeff_12_3 : psiCoeff 12 3 = psi_12_3 := by
  rw [psiCoeff_add 6 6 3, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_zero, CommQAlg.zero_add, psiCoeff_6_0, psiCoeff_6_1, psiCoeff_6_2, psiCoeff_6_3]
  decide
private theorem psiCoeff_12_4 : psiCoeff 12 4 = psi_12_4 := by
  rw [psiCoeff_add 6 6 4, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_zero, CommQAlg.zero_add, psiCoeff_6_0, psiCoeff_6_1, psiCoeff_6_2, psiCoeff_6_3, psiCoeff_6_4]
  decide
private theorem psiCoeff_12_5 : psiCoeff 12 5 = psi_12_5 := by
  rw [psiCoeff_add 6 6 5, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_zero, CommQAlg.zero_add, psiCoeff_6_0, psiCoeff_6_1, psiCoeff_6_2, psiCoeff_6_3, psiCoeff_6_4, psiCoeff_6_5]
  change QMod.add (QMod.add (QMod.add (QMod.add (QMod.add (QMod.mul psi_6_0 psi_6_5) (QMod.mul psi_6_1 psi_6_4)) (QMod.mul psi_6_2 psi_6_3)) (QMod.mul psi_6_3 psi_6_2)) (QMod.mul psi_6_4 psi_6_1)) (QMod.mul psi_6_5 psi_6_0) = psi_12_5
  have h0 : QMod.mul psi_6_0 psi_6_5 = psi_6_5 := QMod.one_mul psi_6_5
  have hLast : QMod.mul psi_6_5 psi_6_0 = psi_6_5 := QMod.mul_one psi_6_5
  have p1 : QMod.mul psi_6_1 psi_6_4 = ⟨[((1, 2, 0), qLit (-1) 1433600), ((2, 0, 1), qLit (-1) 483840), ((3, 1, 0), qLit (-1) 61440), ((5, 0, 0), qLit (-1) 24576)], by decide⟩ := by decide
  have p2 : QMod.mul psi_6_2 psi_6_3 = ⟨[((0, 1, 1), qLit (-1) 14515200), ((1, 2, 0), qLit (-1) 921600), ((2, 0, 1), qLit (-1) 967680), ((3, 1, 0), qLit (-1) 46080), ((5, 0, 0), qLit (-1) 12288)], by decide⟩ := by decide
  rw [h0, hLast, QMod.mul_comm psi_6_3 psi_6_2, QMod.mul_comm psi_6_4 psi_6_1, p1, p2]
  have s1 : QMod.add (psi_6_5) (⟨[((1, 2, 0), qLit (-1) 1433600), ((2, 0, 1), qLit (-1) 483840), ((3, 1, 0), qLit (-1) 61440), ((5, 0, 0), qLit (-1) 24576)], by decide⟩) = ⟨[((0, 1, 1), qLit (-13) 159667200), ((1, 2, 0), qLit (-1) 716800), ((2, 0, 1), qLit (-1) 322560), ((3, 1, 0), qLit (-1) 46080), ((5, 0, 0), qLit (-1) 20480)], by decide⟩ := by decide
  rw [s1]
  have s2 : QMod.add (⟨[((0, 1, 1), qLit (-13) 159667200), ((1, 2, 0), qLit (-1) 716800), ((2, 0, 1), qLit (-1) 322560), ((3, 1, 0), qLit (-1) 46080), ((5, 0, 0), qLit (-1) 20480)], by decide⟩) (⟨[((0, 1, 1), qLit (-1) 14515200), ((1, 2, 0), qLit (-1) 921600), ((2, 0, 1), qLit (-1) 967680), ((3, 1, 0), qLit (-1) 46080), ((5, 0, 0), qLit (-1) 12288)], by decide⟩) = ⟨[((0, 1, 1), qLit (-1) 6652800), ((1, 2, 0), qLit (-1) 403200), ((2, 0, 1), qLit (-1) 241920), ((3, 1, 0), qLit (-1) 23040), ((5, 0, 0), qLit (-1) 7680)], by decide⟩ := by decide
  rw [s2]
  have s3 : QMod.add (⟨[((0, 1, 1), qLit (-1) 6652800), ((1, 2, 0), qLit (-1) 403200), ((2, 0, 1), qLit (-1) 241920), ((3, 1, 0), qLit (-1) 23040), ((5, 0, 0), qLit (-1) 7680)], by decide⟩) (⟨[((0, 1, 1), qLit (-1) 14515200), ((1, 2, 0), qLit (-1) 921600), ((2, 0, 1), qLit (-1) 967680), ((3, 1, 0), qLit (-1) 46080), ((5, 0, 0), qLit (-1) 12288)], by decide⟩) = ⟨[((0, 1, 1), qLit (-1) 4561920), ((1, 2, 0), qLit (-23) 6451200), ((2, 0, 1), qLit (-1) 193536), ((3, 1, 0), qLit (-1) 15360), ((5, 0, 0), qLit (-13) 61440)], by decide⟩ := by decide
  rw [s3]
  have s4 : QMod.add (⟨[((0, 1, 1), qLit (-1) 4561920), ((1, 2, 0), qLit (-23) 6451200), ((2, 0, 1), qLit (-1) 193536), ((3, 1, 0), qLit (-1) 15360), ((5, 0, 0), qLit (-13) 61440)], by decide⟩) (⟨[((1, 2, 0), qLit (-1) 1433600), ((2, 0, 1), qLit (-1) 483840), ((3, 1, 0), qLit (-1) 61440), ((5, 0, 0), qLit (-1) 24576)], by decide⟩) = ⟨[((0, 1, 1), qLit (-1) 4561920), ((1, 2, 0), qLit (-11) 2580480), ((2, 0, 1), qLit (-1) 138240), ((3, 1, 0), qLit (-1) 12288), ((5, 0, 0), qLit (-31) 122880)], by decide⟩ := by decide
  rw [s4]
  decide
private theorem psiCoeff_12_6 : psiCoeff 12 6 = psi_12_6 := by
  rw [psiCoeff_add 6 6 6, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_zero, CommQAlg.zero_add, psiCoeff_6_0, psiCoeff_6_1, psiCoeff_6_2, psiCoeff_6_3, psiCoeff_6_4, psiCoeff_6_5, psiCoeff_6_6]
  change QMod.add (QMod.add (QMod.add (QMod.add (QMod.add (QMod.add (QMod.mul psi_6_0 psi_6_6) (QMod.mul psi_6_1 psi_6_5)) (QMod.mul psi_6_2 psi_6_4)) (QMod.mul psi_6_3 psi_6_3)) (QMod.mul psi_6_4 psi_6_2)) (QMod.mul psi_6_5 psi_6_1)) (QMod.mul psi_6_6 psi_6_0) = psi_12_6
  have h0 : QMod.mul psi_6_0 psi_6_6 = psi_6_6 := QMod.one_mul psi_6_6
  have hLast : QMod.mul psi_6_6 psi_6_0 = psi_6_6 := QMod.mul_one psi_6_6
  have p1 : QMod.mul psi_6_1 psi_6_5 = ⟨[((1, 1, 1), qLit 13 638668800), ((2, 2, 0), qLit 1 5734400), ((3, 0, 1), qLit 1 3870720), ((4, 1, 0), qLit 1 737280), ((6, 0, 0), qLit 1 491520)], by decide⟩ := by decide
  have p2 : QMod.mul psi_6_2 psi_6_4 = ⟨[((0, 3, 0), qLit 1 172032000), ((1, 1, 1), qLit 1 58060800), ((2, 2, 0), qLit 23 103219200), ((3, 0, 1), qLit 1 3870720), ((4, 1, 0), qLit 7 2949120), ((6, 0, 0), qLit 1 196608)], by decide⟩ := by decide
  have p3 : QMod.mul psi_6_3 psi_6_3 = ⟨[((0, 0, 2), qLit 1 914457600), ((1, 1, 1), qLit 1 29030400), ((2, 2, 0), qLit 1 3686400), ((3, 0, 1), qLit 1 5806080), ((4, 1, 0), qLit 1 368640), ((6, 0, 0), qLit 1 147456)], by decide⟩ := by decide
  rw [h0, hLast, QMod.mul_comm psi_6_4 psi_6_2, QMod.mul_comm psi_6_5 psi_6_1, p1, p2, p3]
  have s1 : QMod.add (psi_6_6) (⟨[((1, 1, 1), qLit 13 638668800), ((2, 2, 0), qLit 1 5734400), ((3, 0, 1), qLit 1 3870720), ((4, 1, 0), qLit 1 737280), ((6, 0, 0), qLit 1 491520)], by decide⟩) = ⟨[((0, 0, 2), qLit 1 1556755200), ((0, 3, 0), qLit 73 24600576000), ((1, 1, 1), qLit 13 319334400), ((2, 2, 0), qLit 3 11468800), ((3, 0, 1), qLit 1 2903040), ((4, 1, 0), qLit 1 589824), ((6, 0, 0), qLit 7 2949120)], by decide⟩ := by decide
  rw [s1]
  have s2 : QMod.add (⟨[((0, 0, 2), qLit 1 1556755200), ((0, 3, 0), qLit 73 24600576000), ((1, 1, 1), qLit 13 319334400), ((2, 2, 0), qLit 3 11468800), ((3, 0, 1), qLit 1 2903040), ((4, 1, 0), qLit 1 589824), ((6, 0, 0), qLit 7 2949120)], by decide⟩) (⟨[((0, 3, 0), qLit 1 172032000), ((1, 1, 1), qLit 1 58060800), ((2, 2, 0), qLit 23 103219200), ((3, 0, 1), qLit 1 3870720), ((4, 1, 0), qLit 7 2949120), ((6, 0, 0), qLit 1 196608)], by decide⟩) = ⟨[((0, 0, 2), qLit 1 1556755200), ((0, 3, 0), qLit 9 1025024000), ((1, 1, 1), qLit 37 638668800), ((2, 2, 0), qLit 1 2064384), ((3, 0, 1), qLit 1 1658880), ((4, 1, 0), qLit 1 245760), ((6, 0, 0), qLit 11 1474560)], by decide⟩ := by decide
  rw [s2]
  have s3 : QMod.add (⟨[((0, 0, 2), qLit 1 1556755200), ((0, 3, 0), qLit 9 1025024000), ((1, 1, 1), qLit 37 638668800), ((2, 2, 0), qLit 1 2064384), ((3, 0, 1), qLit 1 1658880), ((4, 1, 0), qLit 1 245760), ((6, 0, 0), qLit 11 1474560)], by decide⟩) (⟨[((0, 0, 2), qLit 1 914457600), ((1, 1, 1), qLit 1 29030400), ((2, 2, 0), qLit 1 3686400), ((3, 0, 1), qLit 1 5806080), ((4, 1, 0), qLit 1 368640), ((6, 0, 0), qLit 1 147456)], by decide⟩) = ⟨[((0, 0, 2), qLit 227 130767436800), ((0, 3, 0), qLit 9 1025024000), ((1, 1, 1), qLit 59 638668800), ((2, 2, 0), qLit 13 17203200), ((3, 0, 1), qLit 1 1290240), ((4, 1, 0), qLit 1 147456), ((6, 0, 0), qLit 7 491520)], by decide⟩ := by decide
  rw [s3]
  have s4 : QMod.add (⟨[((0, 0, 2), qLit 227 130767436800), ((0, 3, 0), qLit 9 1025024000), ((1, 1, 1), qLit 59 638668800), ((2, 2, 0), qLit 13 17203200), ((3, 0, 1), qLit 1 1290240), ((4, 1, 0), qLit 1 147456), ((6, 0, 0), qLit 7 491520)], by decide⟩) (⟨[((0, 3, 0), qLit 1 172032000), ((1, 1, 1), qLit 1 58060800), ((2, 2, 0), qLit 23 103219200), ((3, 0, 1), qLit 1 3870720), ((4, 1, 0), qLit 7 2949120), ((6, 0, 0), qLit 1 196608)], by decide⟩) = ⟨[((0, 0, 2), qLit 227 130767436800), ((0, 3, 0), qLit 359 24600576000), ((1, 1, 1), qLit 1 9123840), ((2, 2, 0), qLit 101 103219200), ((3, 0, 1), qLit 1 967680), ((4, 1, 0), qLit 3 327680), ((6, 0, 0), qLit 19 983040)], by decide⟩ := by decide
  rw [s4]
  have s5 : QMod.add (⟨[((0, 0, 2), qLit 227 130767436800), ((0, 3, 0), qLit 359 24600576000), ((1, 1, 1), qLit 1 9123840), ((2, 2, 0), qLit 101 103219200), ((3, 0, 1), qLit 1 967680), ((4, 1, 0), qLit 3 327680), ((6, 0, 0), qLit 19 983040)], by decide⟩) (⟨[((1, 1, 1), qLit 13 638668800), ((2, 2, 0), qLit 1 5734400), ((3, 0, 1), qLit 1 3870720), ((4, 1, 0), qLit 1 737280), ((6, 0, 0), qLit 1 491520)], by decide⟩) = ⟨[((0, 0, 2), qLit 227 130767436800), ((0, 3, 0), qLit 359 24600576000), ((1, 1, 1), qLit 83 638668800), ((2, 2, 0), qLit 17 14745600), ((3, 0, 1), qLit 1 774144), ((4, 1, 0), qLit 31 2949120), ((6, 0, 0), qLit 7 327680)], by decide⟩ := by decide
  rw [s5]
  decide
private theorem psiCoeff_13_6 : psiCoeff 13 6 = psi_13_6 := by
  rw [psiCoeff_add 12 1 6, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_zero, CommQAlg.zero_add, psiCoeff_12_0, psiCoeff_12_1, psiCoeff_12_2, psiCoeff_12_3, psiCoeff_12_4, psiCoeff_12_5, psiCoeff_12_6, psiCoeff_1_0, psiCoeff_1_1, psiCoeff_1_2, psiCoeff_1_3, psiCoeff_1_4, psiCoeff_1_5, psiCoeff_1_6]
  change QMod.add (QMod.add (QMod.add (QMod.add (QMod.add (QMod.add (QMod.mul psi_12_0 psi_1_6) (QMod.mul psi_12_1 psi_1_5)) (QMod.mul psi_12_2 psi_1_4)) (QMod.mul psi_12_3 psi_1_3)) (QMod.mul psi_12_4 psi_1_2)) (QMod.mul psi_12_5 psi_1_1)) (QMod.mul psi_12_6 psi_1_0) = psi_13_6
  have h0 : QMod.mul psi_12_0 psi_1_6 = psi_1_6 := QMod.one_mul psi_1_6
  have hLast : QMod.mul psi_12_6 psi_1_0 = psi_12_6 := QMod.mul_one psi_12_6
  have p1 : QMod.mul psi_12_1 psi_1_5 = ⟨[((1, 1, 1), qLit 23 11496038400), ((2, 2, 0), qLit 19 5573836800), ((3, 0, 1), qLit 1 418037760), ((4, 1, 0), qLit 1 477757440), ((6, 0, 0), qLit 1 1911029760)], by decide⟩ := by decide
  have p2 : QMod.mul psi_12_2 psi_1_4 = ⟨[((0, 3, 0), qLit 19 27869184000), ((1, 1, 1), qLit 1 1045094400), ((2, 2, 0), qLit 121 5573836800), ((3, 0, 1), qLit 1 34836480), ((4, 1, 0), qLit 73 1911029760), ((6, 0, 0), qLit 1 63700992)], by decide⟩ := by decide
  have p3 : QMod.mul psi_12_3 psi_1_3 = ⟨[((0, 0, 2), qLit 1 2743372800), ((1, 1, 1), qLit 13 1045094400), ((2, 2, 0), qLit 1 33177600), ((3, 0, 1), qLit 29 250822656), ((4, 1, 0), qLit 13 39813120), ((6, 0, 0), qLit 1 3981312)], by decide⟩ := by decide
  have p4 : QMod.mul psi_12_4 psi_1_2 = ⟨[((0, 3, 0), qLit 1 290304000), ((1, 1, 1), qLit 1 87091200), ((2, 2, 0), qLit 11 58060800), ((3, 0, 1), qLit 1 34836480), ((4, 1, 0), qLit 1 737280), ((6, 0, 0), qLit 1 442368)], by decide⟩ := by decide
  have p5 : QMod.mul psi_12_5 psi_1_1 = ⟨[((1, 1, 1), qLit 1 79833600), ((2, 2, 0), qLit 1 4838400), ((3, 0, 1), qLit 1 2903040), ((4, 1, 0), qLit 1 276480), ((6, 0, 0), qLit 1 92160)], by decide⟩ := by decide
  rw [h0, hLast, p1, p2, p3, p4, p5]
  have s1 : QMod.add (psi_1_6) (⟨[((1, 1, 1), qLit 23 11496038400), ((2, 2, 0), qLit 19 5573836800), ((3, 0, 1), qLit 1 418037760), ((4, 1, 0), qLit 1 477757440), ((6, 0, 0), qLit 1 1911029760)], by decide⟩) = ⟨[((0, 0, 2), qLit 293 9415255449600), ((0, 3, 0), qLit 10181 143470559232000), ((1, 1, 1), qLit 299 137952460800), ((2, 2, 0), qLit 19 5350883328), ((3, 0, 1), qLit 37 15049359360), ((4, 1, 0), qLit 49 22932357120), ((6, 0, 0), qLit 73 137594142720)], by decide⟩ := by decide
  rw [s1]
  have s2 : QMod.add (⟨[((0, 0, 2), qLit 293 9415255449600), ((0, 3, 0), qLit 10181 143470559232000), ((1, 1, 1), qLit 299 137952460800), ((2, 2, 0), qLit 19 5350883328), ((3, 0, 1), qLit 37 15049359360), ((4, 1, 0), qLit 49 22932357120), ((6, 0, 0), qLit 73 137594142720)], by decide⟩) (⟨[((0, 3, 0), qLit 19 27869184000), ((1, 1, 1), qLit 1 1045094400), ((2, 2, 0), qLit 121 5573836800), ((3, 0, 1), qLit 1 34836480), ((4, 1, 0), qLit 73 1911029760), ((6, 0, 0), qLit 1 63700992)], by decide⟩) = ⟨[((0, 0, 2), qLit 293 9415255449600), ((0, 3, 0), qLit 107993 143470559232000), ((1, 1, 1), qLit 431 137952460800), ((2, 2, 0), qLit 3379 133772083200), ((3, 0, 1), qLit 67 2149908480), ((4, 1, 0), qLit 185 4586471424), ((6, 0, 0), qLit 2233 137594142720)], by decide⟩ := by decide
  rw [s2]
  have s3 : QMod.add (⟨[((0, 0, 2), qLit 293 9415255449600), ((0, 3, 0), qLit 107993 143470559232000), ((1, 1, 1), qLit 431 137952460800), ((2, 2, 0), qLit 3379 133772083200), ((3, 0, 1), qLit 67 2149908480), ((4, 1, 0), qLit 185 4586471424), ((6, 0, 0), qLit 2233 137594142720)], by decide⟩) (⟨[((0, 0, 2), qLit 1 2743372800), ((1, 1, 1), qLit 13 1045094400), ((2, 2, 0), qLit 1 33177600), ((3, 0, 1), qLit 29 250822656), ((4, 1, 0), qLit 13 39813120), ((6, 0, 0), qLit 1 3981312)], by decide⟩) = ⟨[((0, 0, 2), qLit 149 376610217984), ((0, 3, 0), qLit 107993 143470559232000), ((1, 1, 1), qLit 2147 137952460800), ((2, 2, 0), qLit 7411 133772083200), ((3, 0, 1), qLit 2209 15049359360), ((4, 1, 0), qLit 8413 22932357120), ((6, 0, 0), qLit 36793 137594142720)], by decide⟩ := by decide
  rw [s3]
  have s4 : QMod.add (⟨[((0, 0, 2), qLit 149 376610217984), ((0, 3, 0), qLit 107993 143470559232000), ((1, 1, 1), qLit 2147 137952460800), ((2, 2, 0), qLit 7411 133772083200), ((3, 0, 1), qLit 2209 15049359360), ((4, 1, 0), qLit 8413 22932357120), ((6, 0, 0), qLit 36793 137594142720)], by decide⟩) (⟨[((0, 3, 0), qLit 1 290304000), ((1, 1, 1), qLit 1 87091200), ((2, 2, 0), qLit 11 58060800), ((3, 0, 1), qLit 1 34836480), ((4, 1, 0), qLit 1 737280), ((6, 0, 0), qLit 1 442368)], by decide⟩) = ⟨[((0, 0, 2), qLit 149 376610217984), ((0, 3, 0), qLit 602201 143470559232000), ((1, 1, 1), qLit 533 19707494400), ((2, 2, 0), qLit 6551 26754416640), ((3, 0, 1), qLit 2641 15049359360), ((4, 1, 0), qLit 39517 22932357120), ((6, 0, 0), qLit 347833 137594142720)], by decide⟩ := by decide
  rw [s4]
  have s5 : QMod.add (⟨[((0, 0, 2), qLit 149 376610217984), ((0, 3, 0), qLit 602201 143470559232000), ((1, 1, 1), qLit 533 19707494400), ((2, 2, 0), qLit 6551 26754416640), ((3, 0, 1), qLit 2641 15049359360), ((4, 1, 0), qLit 39517 22932357120), ((6, 0, 0), qLit 347833 137594142720)], by decide⟩) (⟨[((1, 1, 1), qLit 1 79833600), ((2, 2, 0), qLit 1 4838400), ((3, 0, 1), qLit 1 2903040), ((4, 1, 0), qLit 1 276480), ((6, 0, 0), qLit 1 92160)], by decide⟩) = ⟨[((0, 0, 2), qLit 149 376610217984), ((0, 3, 0), qLit 602201 143470559232000), ((1, 1, 1), qLit 5459 137952460800), ((2, 2, 0), qLit 8629 19110297600), ((3, 0, 1), qLit 1565 3009871872), ((4, 1, 0), qLit 122461 22932357120), ((6, 0, 0), qLit 368165 27518828544)], by decide⟩ := by decide
  rw [s5]
  decide

private def betaPow_5_1 : PolyQMod := [⟨[((0, 0, 0), qLit 7 2)], by decide⟩, ⟨[((0, 0, 0), qLit 5 1)], by decide⟩]
private theorem betaPoly_pow_5_1 : PolyQMod.pow (PolyQMod.betaPoly 5) 1 = betaPow_5_1 := by decide
private def betaPow_5_2 : PolyQMod := [⟨[((0, 0, 0), qLit 49 4)], by decide⟩, ⟨[((0, 0, 0), qLit 35 1)], by decide⟩, ⟨[((0, 0, 0), qLit 25 1)], by decide⟩]
private theorem betaPoly_pow_5_2 : PolyQMod.pow (PolyQMod.betaPoly 5) 2 = betaPow_5_2 := by
  change PolyQMod.mul (PolyQMod.betaPoly 5) (PolyQMod.pow (PolyQMod.betaPoly 5) 1) = betaPow_5_2
  rw [betaPoly_pow_5_1]; decide
private def betaPow_5_3 : PolyQMod := [⟨[((0, 0, 0), qLit 343 8)], by decide⟩, ⟨[((0, 0, 0), qLit 735 4)], by decide⟩, ⟨[((0, 0, 0), qLit 525 2)], by decide⟩, ⟨[((0, 0, 0), qLit 125 1)], by decide⟩]
private theorem betaPoly_pow_5_3 : PolyQMod.pow (PolyQMod.betaPoly 5) 3 = betaPow_5_3 := by
  change PolyQMod.mul (PolyQMod.betaPoly 5) (PolyQMod.pow (PolyQMod.betaPoly 5) 2) = betaPow_5_3
  rw [betaPoly_pow_5_2]; decide
private def betaPow_5_4 : PolyQMod := [⟨[((0, 0, 0), qLit 2401 16)], by decide⟩, ⟨[((0, 0, 0), qLit 1715 2)], by decide⟩, ⟨[((0, 0, 0), qLit 3675 2)], by decide⟩, ⟨[((0, 0, 0), qLit 1750 1)], by decide⟩, ⟨[((0, 0, 0), qLit 625 1)], by decide⟩]
private theorem betaPoly_pow_5_4 : PolyQMod.pow (PolyQMod.betaPoly 5) 4 = betaPow_5_4 := by
  change PolyQMod.mul (PolyQMod.betaPoly 5) (PolyQMod.pow (PolyQMod.betaPoly 5) 3) = betaPow_5_4
  rw [betaPoly_pow_5_3]; decide
private def fcX_5 : PolyQMod := [⟨[((0, 0, 0), qLit 5 1)], by decide⟩, ⟨[((0, 0, 0), qLit 5 1)], by decide⟩]
private theorem fcX_5_eq : PolyQMod.smulQ (RatQ.ofNat 5) (PolyQMod.add PolyQMod.varR PolyQMod.one) = fcX_5 := by decide
private def fcFF_5_1 : PolyQMod := [⟨[((0, 0, 0), qLit 5 1)], by decide⟩, ⟨[((0, 0, 0), qLit 5 1)], by decide⟩]
private theorem fcFF_5_1_eq : fallingFactPoly fcX_5 1 = fcFF_5_1 := by decide
private def fcFF_5_2 : PolyQMod := [⟨[((0, 0, 0), qLit 20 1)], by decide⟩, ⟨[((0, 0, 0), qLit 45 1)], by decide⟩, ⟨[((0, 0, 0), qLit 25 1)], by decide⟩]
private theorem fcFF_5_2_eq : fallingFactPoly fcX_5 2 = fcFF_5_2 := by
  unfold fallingFactPoly; rw [fcFF_5_1_eq]; decide
private def fcFF_5_3 : PolyQMod := [⟨[((0, 0, 0), qLit 60 1)], by decide⟩, ⟨[((0, 0, 0), qLit 235 1)], by decide⟩, ⟨[((0, 0, 0), qLit 300 1)], by decide⟩, ⟨[((0, 0, 0), qLit 125 1)], by decide⟩]
private theorem fcFF_5_3_eq : fallingFactPoly fcX_5 3 = fcFF_5_3 := by
  unfold fallingFactPoly; rw [fcFF_5_2_eq]; decide
private def fcFF_5_4 : PolyQMod := [⟨[((0, 0, 0), qLit 120 1)], by decide⟩, ⟨[((0, 0, 0), qLit 770 1)], by decide⟩, ⟨[((0, 0, 0), qLit 1775 1)], by decide⟩, ⟨[((0, 0, 0), qLit 1750 1)], by decide⟩, ⟨[((0, 0, 0), qLit 625 1)], by decide⟩]
private theorem fcFF_5_4_eq : fallingFactPoly fcX_5 4 = fcFF_5_4 := by
  unfold fallingFactPoly; rw [fcFF_5_3_eq]; decide
private def fcPoly_5_lit : PolyQMod := [QMod.one, ⟨[((0, 0, 0), qLit 77 12)], by decide⟩, ⟨[((0, 0, 0), qLit 355 24)], by decide⟩, ⟨[((0, 0, 0), qLit 175 12)], by decide⟩, ⟨[((0, 0, 0), qLit 125 24)], by decide⟩]
private theorem fussCatalanPoly_5_eq : fussCatalanPoly 5 = fcPoly_5_lit := by
  unfold fussCatalanPoly; dsimp only; rw [fcX_5_eq, fcFF_5_4_eq]
  have hc : RatQ.inv (RatQ.ofNat 5) * RatQ.inv (RatQ.ofNat (fact 4)) = qLit 1 120 := by decide
  rw [hc]; decide
private def betaPow_7_1 : PolyQMod := [⟨[((0, 0, 0), qLit 9 2)], by decide⟩, ⟨[((0, 0, 0), qLit 7 1)], by decide⟩]
private theorem betaPoly_pow_7_1 : PolyQMod.pow (PolyQMod.betaPoly 7) 1 = betaPow_7_1 := by decide
private def betaPow_7_2 : PolyQMod := [⟨[((0, 0, 0), qLit 81 4)], by decide⟩, ⟨[((0, 0, 0), qLit 63 1)], by decide⟩, ⟨[((0, 0, 0), qLit 49 1)], by decide⟩]
private theorem betaPoly_pow_7_2 : PolyQMod.pow (PolyQMod.betaPoly 7) 2 = betaPow_7_2 := by
  change PolyQMod.mul (PolyQMod.betaPoly 7) (PolyQMod.pow (PolyQMod.betaPoly 7) 1) = betaPow_7_2
  rw [betaPoly_pow_7_1]; decide
private def betaPow_7_3 : PolyQMod := [⟨[((0, 0, 0), qLit 729 8)], by decide⟩, ⟨[((0, 0, 0), qLit 1701 4)], by decide⟩, ⟨[((0, 0, 0), qLit 1323 2)], by decide⟩, ⟨[((0, 0, 0), qLit 343 1)], by decide⟩]
private theorem betaPoly_pow_7_3 : PolyQMod.pow (PolyQMod.betaPoly 7) 3 = betaPow_7_3 := by
  change PolyQMod.mul (PolyQMod.betaPoly 7) (PolyQMod.pow (PolyQMod.betaPoly 7) 2) = betaPow_7_3
  rw [betaPoly_pow_7_2]; decide
private def betaPow_7_4 : PolyQMod := [⟨[((0, 0, 0), qLit 6561 16)], by decide⟩, ⟨[((0, 0, 0), qLit 5103 2)], by decide⟩, ⟨[((0, 0, 0), qLit 11907 2)], by decide⟩, ⟨[((0, 0, 0), qLit 6174 1)], by decide⟩, ⟨[((0, 0, 0), qLit 2401 1)], by decide⟩]
private theorem betaPoly_pow_7_4 : PolyQMod.pow (PolyQMod.betaPoly 7) 4 = betaPow_7_4 := by
  change PolyQMod.mul (PolyQMod.betaPoly 7) (PolyQMod.pow (PolyQMod.betaPoly 7) 3) = betaPow_7_4
  rw [betaPoly_pow_7_3]; decide
private def betaPow_7_5 : PolyQMod := [⟨[((0, 0, 0), qLit 59049 32)], by decide⟩, ⟨[((0, 0, 0), qLit 229635 16)], by decide⟩, ⟨[((0, 0, 0), qLit 178605 4)], by decide⟩, ⟨[((0, 0, 0), qLit 138915 2)], by decide⟩, ⟨[((0, 0, 0), qLit 108045 2)], by decide⟩, ⟨[((0, 0, 0), qLit 16807 1)], by decide⟩]
private theorem betaPoly_pow_7_5 : PolyQMod.pow (PolyQMod.betaPoly 7) 5 = betaPow_7_5 := by
  change PolyQMod.mul (PolyQMod.betaPoly 7) (PolyQMod.pow (PolyQMod.betaPoly 7) 4) = betaPow_7_5
  rw [betaPoly_pow_7_4]; decide
private def betaPow_7_6 : PolyQMod := [⟨[((0, 0, 0), qLit 531441 64)], by decide⟩, ⟨[((0, 0, 0), qLit 1240029 16)], by decide⟩, ⟨[((0, 0, 0), qLit 4822335 16)], by decide⟩, ⟨[((0, 0, 0), qLit 1250235 2)], by decide⟩, ⟨[((0, 0, 0), qLit 2917215 4)], by decide⟩, ⟨[((0, 0, 0), qLit 453789 1)], by decide⟩, ⟨[((0, 0, 0), qLit 117649 1)], by decide⟩]
private theorem betaPoly_pow_7_6 : PolyQMod.pow (PolyQMod.betaPoly 7) 6 = betaPow_7_6 := by
  change PolyQMod.mul (PolyQMod.betaPoly 7) (PolyQMod.pow (PolyQMod.betaPoly 7) 5) = betaPow_7_6
  rw [betaPoly_pow_7_5]; decide
private def fcX_7 : PolyQMod := [⟨[((0, 0, 0), qLit 7 1)], by decide⟩, ⟨[((0, 0, 0), qLit 7 1)], by decide⟩]
private theorem fcX_7_eq : PolyQMod.smulQ (RatQ.ofNat 7) (PolyQMod.add PolyQMod.varR PolyQMod.one) = fcX_7 := by decide
private def fcFF_7_1 : PolyQMod := [⟨[((0, 0, 0), qLit 7 1)], by decide⟩, ⟨[((0, 0, 0), qLit 7 1)], by decide⟩]
private theorem fcFF_7_1_eq : fallingFactPoly fcX_7 1 = fcFF_7_1 := by decide
private def fcFF_7_2 : PolyQMod := [⟨[((0, 0, 0), qLit 42 1)], by decide⟩, ⟨[((0, 0, 0), qLit 91 1)], by decide⟩, ⟨[((0, 0, 0), qLit 49 1)], by decide⟩]
private theorem fcFF_7_2_eq : fallingFactPoly fcX_7 2 = fcFF_7_2 := by
  unfold fallingFactPoly; rw [fcFF_7_1_eq]; decide
private def fcFF_7_3 : PolyQMod := [⟨[((0, 0, 0), qLit 210 1)], by decide⟩, ⟨[((0, 0, 0), qLit 749 1)], by decide⟩, ⟨[((0, 0, 0), qLit 882 1)], by decide⟩, ⟨[((0, 0, 0), qLit 343 1)], by decide⟩]
private theorem fcFF_7_3_eq : fallingFactPoly fcX_7 3 = fcFF_7_3 := by
  unfold fallingFactPoly; rw [fcFF_7_2_eq]; decide
private def fcFF_7_4 : PolyQMod := [⟨[((0, 0, 0), qLit 840 1)], by decide⟩, ⟨[((0, 0, 0), qLit 4466 1)], by decide⟩, ⟨[((0, 0, 0), qLit 8771 1)], by decide⟩, ⟨[((0, 0, 0), qLit 7546 1)], by decide⟩, ⟨[((0, 0, 0), qLit 2401 1)], by decide⟩]
private theorem fcFF_7_4_eq : fallingFactPoly fcX_7 4 = fcFF_7_4 := by
  unfold fallingFactPoly; rw [fcFF_7_3_eq]; decide
private def fcFF_7_5 : PolyQMod := [⟨[((0, 0, 0), qLit 2520 1)], by decide⟩, ⟨[((0, 0, 0), qLit 19278 1)], by decide⟩, ⟨[((0, 0, 0), qLit 57575 1)], by decide⟩, ⟨[((0, 0, 0), qLit 84035 1)], by decide⟩, ⟨[((0, 0, 0), qLit 60025 1)], by decide⟩, ⟨[((0, 0, 0), qLit 16807 1)], by decide⟩]
private theorem fcFF_7_5_eq : fallingFactPoly fcX_7 5 = fcFF_7_5 := by
  unfold fallingFactPoly; rw [fcFF_7_4_eq]; decide
private def fcFF_7_6 : PolyQMod := [⟨[((0, 0, 0), qLit 5040 1)], by decide⟩, ⟨[((0, 0, 0), qLit 56196 1)], by decide⟩, ⟨[((0, 0, 0), qLit 250096 1)], by decide⟩, ⟨[((0, 0, 0), qLit 571095 1)], by decide⟩, ⟨[((0, 0, 0), qLit 708295 1)], by decide⟩, ⟨[((0, 0, 0), qLit 453789 1)], by decide⟩, ⟨[((0, 0, 0), qLit 117649 1)], by decide⟩]
private theorem fcFF_7_6_eq : fallingFactPoly fcX_7 6 = fcFF_7_6 := by
  unfold fallingFactPoly; rw [fcFF_7_5_eq]; decide
private def fcPoly_7_lit : PolyQMod := [QMod.one, ⟨[((0, 0, 0), qLit 223 20)], by decide⟩, ⟨[((0, 0, 0), qLit 2233 45)], by decide⟩, ⟨[((0, 0, 0), qLit 1813 16)], by decide⟩, ⟨[((0, 0, 0), qLit 20237 144)], by decide⟩, ⟨[((0, 0, 0), qLit 7203 80)], by decide⟩, ⟨[((0, 0, 0), qLit 16807 720)], by decide⟩]
private theorem fussCatalanPoly_7_eq : fussCatalanPoly 7 = fcPoly_7_lit := by
  unfold fussCatalanPoly; dsimp only; rw [fcX_7_eq, fcFF_7_6_eq]
  have hc : RatQ.inv (RatQ.ofNat 7) * RatQ.inv (RatQ.ofNat (fact 6)) = qLit 1 5040 := by decide
  rw [hc]; decide
private def betaPow_8_1 : PolyQMod := [⟨[((0, 0, 0), qLit 5 1)], by decide⟩, ⟨[((0, 0, 0), qLit 8 1)], by decide⟩]
private theorem betaPoly_pow_8_1 : PolyQMod.pow (PolyQMod.betaPoly 8) 1 = betaPow_8_1 := by decide
private def betaPow_8_2 : PolyQMod := [⟨[((0, 0, 0), qLit 25 1)], by decide⟩, ⟨[((0, 0, 0), qLit 80 1)], by decide⟩, ⟨[((0, 0, 0), qLit 64 1)], by decide⟩]
private theorem betaPoly_pow_8_2 : PolyQMod.pow (PolyQMod.betaPoly 8) 2 = betaPow_8_2 := by
  change PolyQMod.mul (PolyQMod.betaPoly 8) (PolyQMod.pow (PolyQMod.betaPoly 8) 1) = betaPow_8_2
  rw [betaPoly_pow_8_1]; decide
private def betaPow_8_3 : PolyQMod := [⟨[((0, 0, 0), qLit 125 1)], by decide⟩, ⟨[((0, 0, 0), qLit 600 1)], by decide⟩, ⟨[((0, 0, 0), qLit 960 1)], by decide⟩, ⟨[((0, 0, 0), qLit 512 1)], by decide⟩]
private theorem betaPoly_pow_8_3 : PolyQMod.pow (PolyQMod.betaPoly 8) 3 = betaPow_8_3 := by
  change PolyQMod.mul (PolyQMod.betaPoly 8) (PolyQMod.pow (PolyQMod.betaPoly 8) 2) = betaPow_8_3
  rw [betaPoly_pow_8_2]; decide
private def betaPow_8_4 : PolyQMod := [⟨[((0, 0, 0), qLit 625 1)], by decide⟩, ⟨[((0, 0, 0), qLit 4000 1)], by decide⟩, ⟨[((0, 0, 0), qLit 9600 1)], by decide⟩, ⟨[((0, 0, 0), qLit 10240 1)], by decide⟩, ⟨[((0, 0, 0), qLit 4096 1)], by decide⟩]
private theorem betaPoly_pow_8_4 : PolyQMod.pow (PolyQMod.betaPoly 8) 4 = betaPow_8_4 := by
  change PolyQMod.mul (PolyQMod.betaPoly 8) (PolyQMod.pow (PolyQMod.betaPoly 8) 3) = betaPow_8_4
  rw [betaPoly_pow_8_3]; decide
private def betaPow_8_5 : PolyQMod := [⟨[((0, 0, 0), qLit 3125 1)], by decide⟩, ⟨[((0, 0, 0), qLit 25000 1)], by decide⟩, ⟨[((0, 0, 0), qLit 80000 1)], by decide⟩, ⟨[((0, 0, 0), qLit 128000 1)], by decide⟩, ⟨[((0, 0, 0), qLit 102400 1)], by decide⟩, ⟨[((0, 0, 0), qLit 32768 1)], by decide⟩]
private theorem betaPoly_pow_8_5 : PolyQMod.pow (PolyQMod.betaPoly 8) 5 = betaPow_8_5 := by
  change PolyQMod.mul (PolyQMod.betaPoly 8) (PolyQMod.pow (PolyQMod.betaPoly 8) 4) = betaPow_8_5
  rw [betaPoly_pow_8_4]; decide
private def betaPow_8_6 : PolyQMod := [⟨[((0, 0, 0), qLit 15625 1)], by decide⟩, ⟨[((0, 0, 0), qLit 150000 1)], by decide⟩, ⟨[((0, 0, 0), qLit 600000 1)], by decide⟩, ⟨[((0, 0, 0), qLit 1280000 1)], by decide⟩, ⟨[((0, 0, 0), qLit 1536000 1)], by decide⟩, ⟨[((0, 0, 0), qLit 983040 1)], by decide⟩, ⟨[((0, 0, 0), qLit 262144 1)], by decide⟩]
private theorem betaPoly_pow_8_6 : PolyQMod.pow (PolyQMod.betaPoly 8) 6 = betaPow_8_6 := by
  change PolyQMod.mul (PolyQMod.betaPoly 8) (PolyQMod.pow (PolyQMod.betaPoly 8) 5) = betaPow_8_6
  rw [betaPoly_pow_8_5]; decide
private def betaPow_8_7 : PolyQMod := [⟨[((0, 0, 0), qLit 78125 1)], by decide⟩, ⟨[((0, 0, 0), qLit 875000 1)], by decide⟩, ⟨[((0, 0, 0), qLit 4200000 1)], by decide⟩, ⟨[((0, 0, 0), qLit 11200000 1)], by decide⟩, ⟨[((0, 0, 0), qLit 17920000 1)], by decide⟩, ⟨[((0, 0, 0), qLit 17203200 1)], by decide⟩, ⟨[((0, 0, 0), qLit 9175040 1)], by decide⟩, ⟨[((0, 0, 0), qLit 2097152 1)], by decide⟩]
private theorem betaPoly_pow_8_7 : PolyQMod.pow (PolyQMod.betaPoly 8) 7 = betaPow_8_7 := by
  change PolyQMod.mul (PolyQMod.betaPoly 8) (PolyQMod.pow (PolyQMod.betaPoly 8) 6) = betaPow_8_7
  rw [betaPoly_pow_8_6]; decide
private def fcX_8 : PolyQMod := [⟨[((0, 0, 0), qLit 8 1)], by decide⟩, ⟨[((0, 0, 0), qLit 8 1)], by decide⟩]
private theorem fcX_8_eq : PolyQMod.smulQ (RatQ.ofNat 8) (PolyQMod.add PolyQMod.varR PolyQMod.one) = fcX_8 := by decide
private def fcFF_8_1 : PolyQMod := [⟨[((0, 0, 0), qLit 8 1)], by decide⟩, ⟨[((0, 0, 0), qLit 8 1)], by decide⟩]
private theorem fcFF_8_1_eq : fallingFactPoly fcX_8 1 = fcFF_8_1 := by decide
private def fcFF_8_2 : PolyQMod := [⟨[((0, 0, 0), qLit 56 1)], by decide⟩, ⟨[((0, 0, 0), qLit 120 1)], by decide⟩, ⟨[((0, 0, 0), qLit 64 1)], by decide⟩]
private theorem fcFF_8_2_eq : fallingFactPoly fcX_8 2 = fcFF_8_2 := by
  unfold fallingFactPoly; rw [fcFF_8_1_eq]; decide
private def fcFF_8_3 : PolyQMod := [⟨[((0, 0, 0), qLit 336 1)], by decide⟩, ⟨[((0, 0, 0), qLit 1168 1)], by decide⟩, ⟨[((0, 0, 0), qLit 1344 1)], by decide⟩, ⟨[((0, 0, 0), qLit 512 1)], by decide⟩]
private theorem fcFF_8_3_eq : fallingFactPoly fcX_8 3 = fcFF_8_3 := by
  unfold fallingFactPoly; rw [fcFF_8_2_eq]; decide
private def fcFF_8_4 : PolyQMod := [⟨[((0, 0, 0), qLit 1680 1)], by decide⟩, ⟨[((0, 0, 0), qLit 8528 1)], by decide⟩, ⟨[((0, 0, 0), qLit 16064 1)], by decide⟩, ⟨[((0, 0, 0), qLit 13312 1)], by decide⟩, ⟨[((0, 0, 0), qLit 4096 1)], by decide⟩]
private theorem fcFF_8_4_eq : fallingFactPoly fcX_8 4 = fcFF_8_4 := by
  unfold fallingFactPoly; rw [fcFF_8_3_eq]; decide
private def fcFF_8_5 : PolyQMod := [⟨[((0, 0, 0), qLit 6720 1)], by decide⟩, ⟨[((0, 0, 0), qLit 47552 1)], by decide⟩, ⟨[((0, 0, 0), qLit 132480 1)], by decide⟩, ⟨[((0, 0, 0), qLit 181760 1)], by decide⟩, ⟨[((0, 0, 0), qLit 122880 1)], by decide⟩, ⟨[((0, 0, 0), qLit 32768 1)], by decide⟩]
private theorem fcFF_8_5_eq : fallingFactPoly fcX_8 5 = fcFF_8_5 := by
  unfold fallingFactPoly; rw [fcFF_8_4_eq]; decide
private def fcFF_8_6 : PolyQMod := [⟨[((0, 0, 0), qLit 20160 1)], by decide⟩, ⟨[((0, 0, 0), qLit 196416 1)], by decide⟩, ⟨[((0, 0, 0), qLit 777856 1)], by decide⟩, ⟨[((0, 0, 0), qLit 1605120 1)], by decide⟩, ⟨[((0, 0, 0), qLit 1822720 1)], by decide⟩, ⟨[((0, 0, 0), qLit 1081344 1)], by decide⟩, ⟨[((0, 0, 0), qLit 262144 1)], by decide⟩]
private theorem fcFF_8_6_eq : fallingFactPoly fcX_8 6 = fcFF_8_6 := by
  unfold fallingFactPoly; rw [fcFF_8_5_eq]; decide
private def fcFF_8_7 : PolyQMod := [⟨[((0, 0, 0), qLit 40320 1)], by decide⟩, ⟨[((0, 0, 0), qLit 554112 1)], by decide⟩, ⟨[((0, 0, 0), qLit 3127040 1)], by decide⟩, ⟨[((0, 0, 0), qLit 9433088 1)], by decide⟩, ⟨[((0, 0, 0), qLit 16486400 1)], by decide⟩, ⟨[((0, 0, 0), qLit 16744448 1)], by decide⟩, ⟨[((0, 0, 0), qLit 9175040 1)], by decide⟩, ⟨[((0, 0, 0), qLit 2097152 1)], by decide⟩]
private theorem fcFF_8_7_eq : fallingFactPoly fcX_8 7 = fcFF_8_7 := by
  unfold fallingFactPoly; rw [fcFF_8_6_eq]; decide
private def fcPoly_8_lit : PolyQMod := [QMod.one, ⟨[((0, 0, 0), qLit 481 35)], by decide⟩, ⟨[((0, 0, 0), qLit 698 9)], by decide⟩, ⟨[((0, 0, 0), qLit 10528 45)], by decide⟩, ⟨[((0, 0, 0), qLit 3680 9)], by decide⟩, ⟨[((0, 0, 0), qLit 18688 45)], by decide⟩, ⟨[((0, 0, 0), qLit 2048 9)], by decide⟩, ⟨[((0, 0, 0), qLit 16384 315)], by decide⟩]
private theorem fussCatalanPoly_8_eq : fussCatalanPoly 8 = fcPoly_8_lit := by
  unfold fussCatalanPoly; dsimp only; rw [fcX_8_eq, fcFF_8_7_eq]
  have hc : RatQ.inv (RatQ.ofNat 8) * RatQ.inv (RatQ.ofNat (fact 7)) = qLit 1 40320 := by decide
  rw [hc]; decide

/-! ### 4. Exact Symbolic All-`r` Columns `k = 1..8` (Eisenstein & Divisor-Sum Bases) -/

/-- **Column 1 (All `r`):** `F_{r, 1} = 1` (pure weight 0). -/
theorem column1_all_r (r : RatQ) :
    masterFormula r 1 = QMod.one := by
  have hpoly : PolyQMod.masterFormulaPoly 1 = PolyQMod.one := by decide
  rw [← PolyQMod.eval_masterFormulaPoly 1 r, hpoly, PolyQMod.eval_one]

/-- **Column 2 (All `r`, Eisenstein Basis):** `F_{r, 2} = (1/2) β₂ = r + 1`. -/
theorem column2_eisenstein_all_r (r : RatQ) :
    masterFormula r 2 = QMod.smulQ (RatQ.ofFrac 1 2 * betaK r 2 ^ 1) QMod.one := by
  have hpoly : PolyQMod.masterFormulaPoly 2 =
      PolyQMod.smulQ (RatQ.ofFrac 1 2) (PolyQMod.smulQMod QMod.one (PolyQMod.pow (PolyQMod.betaPoly 2) 1)) := by
    decide
  rw [← PolyQMod.eval_masterFormulaPoly 2 r, hpoly, eval_betaTerm]

/-- **Column 2 (All `r`, Divisor-Sum Basis):** `F_{r, 2} = C_2^{(r+1)} = r + 1`. -/
theorem column2_divisor_all_r (r : RatQ) :
    masterFormula r 2 = QMod.smulQ (fussCatalan r 2) QMod.one := by
  have hpoly : PolyQMod.masterFormulaPoly 2 = fussCatalanPoly 2 := by decide
  rw [← PolyQMod.eval_masterFormulaPoly 2 r, hpoly, eval_fussCatalanPoly]

/-- **Column 3 (All `r`, Eisenstein Basis):** `F_{r, 3} = (1/6) β₃² - (1/24) E₂`. -/
theorem column3_eisenstein_all_r (r : RatQ) :
    masterFormula r 3 =
      QMod.add
        (QMod.smulQ (RatQ.ofFrac 1 6 * betaK r 3 ^ 2) QMod.one)
        (QMod.smulQ (RatQ.ofFrac (-1) 24) QMod.E2) := by
  have hpoly : PolyQMod.masterFormulaPoly 3 =
      PolyQMod.add
        (PolyQMod.smulQ (RatQ.ofFrac 1 6) (PolyQMod.smulQMod QMod.one (PolyQMod.pow (PolyQMod.betaPoly 3) 2)))
        (PolyQMod.const (QMod.smulQ (RatQ.ofFrac (-1) 24) QMod.E2)) := by
    decide
  rw [← PolyQMod.eval_masterFormulaPoly 3 r, hpoly, PolyQMod.eval_add, eval_betaTerm, PolyQMod.eval_const]

/-- **Column 3 (All `r`, Divisor-Sum Basis):** `F_{r, 3} = C_3^{(r+1)} + Σ₁`. -/
theorem column3_divisor_all_r (r : RatQ) :
    masterFormula r 3 = QMod.add (QMod.smulQ (fussCatalan r 3) QMod.one) Sigma1 := by
  have hpoly : PolyQMod.masterFormulaPoly 3 =
      PolyQMod.add (fussCatalanPoly 3) (PolyQMod.const Sigma1) := by
    decide
  rw [← PolyQMod.eval_masterFormulaPoly 3 r, hpoly, PolyQMod.eval_add,
      eval_fussCatalanPoly, PolyQMod.eval_const]

/-- **Column 4 (All `r`, Eisenstein Basis):** `F_{r, 4} = (1/24) β₄³ - (1/24) β₄ E₂`. -/
theorem column4_eisenstein_all_r (r : RatQ) :
    masterFormula r 4 =
      QMod.add
        (QMod.smulQ (RatQ.ofFrac 1 24 * betaK r 4 ^ 3) QMod.one)
        (QMod.smulQ (RatQ.ofFrac (-1) 24 * betaK r 4 ^ 1) QMod.E2) := by
  have hpoly : PolyQMod.masterFormulaPoly 4 =
      PolyQMod.add
        (PolyQMod.smulQ (RatQ.ofFrac 1 24) (PolyQMod.smulQMod QMod.one (PolyQMod.pow (PolyQMod.betaPoly 4) 3)))
        (PolyQMod.smulQ (RatQ.ofFrac (-1) 24) (PolyQMod.smulQMod QMod.E2 (PolyQMod.pow (PolyQMod.betaPoly 4) 1))) := by
    decide
  rw [← PolyQMod.eval_masterFormulaPoly 4 r, hpoly, PolyQMod.eval_add, eval_betaTerm, eval_betaTerm]

/-- **Column 4 (All `r`, Divisor-Sum Basis):** `F_{r, 4} = C_4^{(r+1)} + β₄ Σ₁` where `β₄ = 4r + 3`. -/
theorem column4_divisor_all_r (r : RatQ) :
    masterFormula r 4 =
      QMod.add
        (QMod.smulQ (fussCatalan r 4) QMod.one)
        (QMod.smulQ (betaK r 4 ^ 1) Sigma1) := by
  have hpoly : PolyQMod.masterFormulaPoly 4 =
      PolyQMod.add
        (fussCatalanPoly 4)
        (PolyQMod.smulQ 1 (PolyQMod.smulQMod Sigma1 (PolyQMod.pow (PolyQMod.betaPoly 4) 1))) := by
    decide
  rw [← PolyQMod.eval_masterFormulaPoly 4 r, hpoly, PolyQMod.eval_add,
      eval_fussCatalanPoly, eval_betaTerm, RatQ.one_mul]

/-- Weight-4 homogeneous Eisenstein polynomial for `k = 5`: `(5/1152) E₂² + (1/2880) E₄`. -/
def k5Wt4Eis : QMod :=
  QMod.add (QMod.mono (2, 0, 0) (RatQ.ofFrac 5 1152)) (QMod.mono (0, 1, 0) (RatQ.ofFrac 1 2880))

/-- **Column 5 (All `r`, Eisenstein Basis):**
    `F_{r, 5} = (1/120) β₅⁴ - (1/48) β₅² E₂ + ((5/1152) E₂² + (1/2880) E₄)`. -/
theorem column5_eisenstein_all_r (r : RatQ) :
    masterFormula r 5 =
      QMod.add
        (QMod.add
          (QMod.smulQ (RatQ.ofFrac 1 120 * betaK r 5 ^ 4) QMod.one)
          (QMod.smulQ (RatQ.ofFrac (-1) 48 * betaK r 5 ^ 2) QMod.E2))
        k5Wt4Eis := by
  unfold masterFormula; dsimp only
  rw [CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_succ,
      CommQAlg.finSum_zero, CommQAlg.zero_add,
      psiCoeff_5_0, psiCoeff_5_1, psiCoeff_5_2]
  have h0 : QMod.smulQ (betaK r 5 ^ 4 * RatQ.inv (RatQ.ofNat (5 * fact 4))) psi_5_0 =
      QMod.smulQ (RatQ.ofFrac 1 120 * betaK r 5 ^ 4) QMod.one := by
    have hc : RatQ.inv (RatQ.ofNat (5 * fact 4)) = RatQ.ofFrac 1 120 := by decide
    rw [hc, RatQ.mul_comm]; rfl
  have h1 : QMod.smulQ (betaK r 5 ^ 2 * RatQ.inv (RatQ.ofNat (5 * fact 2))) psi_5_1 =
      QMod.smulQ (RatQ.ofFrac (-1) 48 * betaK r 5 ^ 2) QMod.E2 := by
    have hc : QMod.smulQ (RatQ.inv (RatQ.ofNat (5 * fact 2))) psi_5_1 =
        QMod.smulQ (RatQ.ofFrac (-1) 48) QMod.E2 := by decide
    rw [QMod.mul_smulQ, hc, ← QMod.mul_smulQ, RatQ.mul_comm]
  have h2 : QMod.smulQ (betaK r 5 ^ 0 * RatQ.inv (RatQ.ofNat (5 * fact 0))) psi_5_2 =
      k5Wt4Eis := by
    have hpow0 : betaK r 5 ^ 0 = 1 := rfl
    have hc : RatQ.inv (RatQ.ofNat (5 * fact 0)) = qLit 1 5 := by decide
    rw [hpow0, RatQ.one_mul, hc]; decide
  change QMod.add (QMod.add _ _) _ = _
  rw [h0, h1, h2]

private def col5EisPoly : PolyQMod :=
  PolyQMod.add
    (PolyQMod.add
      (PolyQMod.smulQ (RatQ.ofFrac 1 120) (PolyQMod.smulQMod QMod.one betaPow_5_4))
      (PolyQMod.smulQ (RatQ.ofFrac (-1) 48) (PolyQMod.smulQMod QMod.E2 betaPow_5_2)))
    (PolyQMod.const k5Wt4Eis)

private def col5DivPoly : PolyQMod :=
  PolyQMod.add
    (PolyQMod.add
      (PolyQMod.add
        fcPoly_5_lit
        (PolyQMod.smulQ (RatQ.ofFrac 1 2) (PolyQMod.smulQMod Sigma1 betaPow_5_2)))
      (PolyQMod.const (QMod.smulQ (RatQ.ofFrac (-5) 4) tSigma1)))
    (PolyQMod.const (QMod.smulQ (RatQ.ofFrac 9 8) Sigma3))

private def col5_canon : PolyQMod := [⟨[((0, 0, 0), qLit 2401 1920), ((0, 1, 0), qLit 1 2880), ((1, 0, 0), qLit (-49) 192), ((2, 0, 0), qLit 5 1152)], by decide⟩, ⟨[((0, 0, 0), qLit 343 48), ((1, 0, 0), qLit (-35) 48)], by decide⟩, ⟨[((0, 0, 0), qLit 245 16), ((1, 0, 0), qLit (-25) 48)], by decide⟩, ⟨[((0, 0, 0), qLit 175 12)], by decide⟩, ⟨[((0, 0, 0), qLit 125 24)], by decide⟩]
private theorem col5_eis_eq : col5EisPoly = col5_canon := by
  unfold col5EisPoly
  have t0 : PolyQMod.smulQ (RatQ.ofFrac 1 120) (PolyQMod.smulQMod QMod.one betaPow_5_4) = [⟨[((0, 0, 0), qLit 2401 1920)], by decide⟩, ⟨[((0, 0, 0), qLit 343 48)], by decide⟩, ⟨[((0, 0, 0), qLit 245 16)], by decide⟩, ⟨[((0, 0, 0), qLit 175 12)], by decide⟩, ⟨[((0, 0, 0), qLit 125 24)], by decide⟩] := by decide
  have t1 : PolyQMod.smulQ (RatQ.ofFrac (-1) 48) (PolyQMod.smulQMod QMod.E2 betaPow_5_2) = [⟨[((1, 0, 0), qLit (-49) 192)], by decide⟩, ⟨[((1, 0, 0), qLit (-35) 48)], by decide⟩, ⟨[((1, 0, 0), qLit (-25) 48)], by decide⟩] := by decide
  have t2 : PolyQMod.const k5Wt4Eis = [⟨[((0, 1, 0), qLit 1 2880), ((2, 0, 0), qLit 5 1152)], by decide⟩] := by decide
  rw [t0, t1, t2]
  have a1 : PolyQMod.add ([⟨[((0, 0, 0), qLit 2401 1920)], by decide⟩, ⟨[((0, 0, 0), qLit 343 48)], by decide⟩, ⟨[((0, 0, 0), qLit 245 16)], by decide⟩, ⟨[((0, 0, 0), qLit 175 12)], by decide⟩, ⟨[((0, 0, 0), qLit 125 24)], by decide⟩]) ([⟨[((1, 0, 0), qLit (-49) 192)], by decide⟩, ⟨[((1, 0, 0), qLit (-35) 48)], by decide⟩, ⟨[((1, 0, 0), qLit (-25) 48)], by decide⟩]) = [⟨[((0, 0, 0), qLit 2401 1920), ((1, 0, 0), qLit (-49) 192)], by decide⟩, ⟨[((0, 0, 0), qLit 343 48), ((1, 0, 0), qLit (-35) 48)], by decide⟩, ⟨[((0, 0, 0), qLit 245 16), ((1, 0, 0), qLit (-25) 48)], by decide⟩, ⟨[((0, 0, 0), qLit 175 12)], by decide⟩, ⟨[((0, 0, 0), qLit 125 24)], by decide⟩] := by decide
  rw [a1]
  decide
private theorem col5_div_eq : col5DivPoly = col5_canon := by
  unfold col5DivPoly
  have t0 : fcPoly_5_lit = [QMod.one, ⟨[((0, 0, 0), qLit 77 12)], by decide⟩, ⟨[((0, 0, 0), qLit 355 24)], by decide⟩, ⟨[((0, 0, 0), qLit 175 12)], by decide⟩, ⟨[((0, 0, 0), qLit 125 24)], by decide⟩] := by decide
  have t1 : PolyQMod.smulQ (RatQ.ofFrac 1 2) (PolyQMod.smulQMod Sigma1 betaPow_5_2) = [⟨[((0, 0, 0), qLit 49 192), ((1, 0, 0), qLit (-49) 192)], by decide⟩, ⟨[((0, 0, 0), qLit 35 48), ((1, 0, 0), qLit (-35) 48)], by decide⟩, ⟨[((0, 0, 0), qLit 25 48), ((1, 0, 0), qLit (-25) 48)], by decide⟩] := by decide
  have t2 : PolyQMod.const (QMod.smulQ (RatQ.ofFrac (-5) 4) tSigma1) = [⟨[((0, 1, 0), qLit (-5) 1152), ((2, 0, 0), qLit 5 1152)], by decide⟩] := by decide
  have t3 : PolyQMod.const (QMod.smulQ (RatQ.ofFrac 9 8) Sigma3) = [⟨[((0, 0, 0), qLit (-3) 640), ((0, 1, 0), qLit 3 640)], by decide⟩] := by decide
  rw [t0, t1, t2, t3]
  have a1 : PolyQMod.add ([QMod.one, ⟨[((0, 0, 0), qLit 77 12)], by decide⟩, ⟨[((0, 0, 0), qLit 355 24)], by decide⟩, ⟨[((0, 0, 0), qLit 175 12)], by decide⟩, ⟨[((0, 0, 0), qLit 125 24)], by decide⟩]) ([⟨[((0, 0, 0), qLit 49 192), ((1, 0, 0), qLit (-49) 192)], by decide⟩, ⟨[((0, 0, 0), qLit 35 48), ((1, 0, 0), qLit (-35) 48)], by decide⟩, ⟨[((0, 0, 0), qLit 25 48), ((1, 0, 0), qLit (-25) 48)], by decide⟩]) = [⟨[((0, 0, 0), qLit 241 192), ((1, 0, 0), qLit (-49) 192)], by decide⟩, ⟨[((0, 0, 0), qLit 343 48), ((1, 0, 0), qLit (-35) 48)], by decide⟩, ⟨[((0, 0, 0), qLit 245 16), ((1, 0, 0), qLit (-25) 48)], by decide⟩, ⟨[((0, 0, 0), qLit 175 12)], by decide⟩, ⟨[((0, 0, 0), qLit 125 24)], by decide⟩] := by decide
  rw [a1]
  have a2 : PolyQMod.add ([⟨[((0, 0, 0), qLit 241 192), ((1, 0, 0), qLit (-49) 192)], by decide⟩, ⟨[((0, 0, 0), qLit 343 48), ((1, 0, 0), qLit (-35) 48)], by decide⟩, ⟨[((0, 0, 0), qLit 245 16), ((1, 0, 0), qLit (-25) 48)], by decide⟩, ⟨[((0, 0, 0), qLit 175 12)], by decide⟩, ⟨[((0, 0, 0), qLit 125 24)], by decide⟩]) ([⟨[((0, 1, 0), qLit (-5) 1152), ((2, 0, 0), qLit 5 1152)], by decide⟩]) = [⟨[((0, 0, 0), qLit 241 192), ((0, 1, 0), qLit (-5) 1152), ((1, 0, 0), qLit (-49) 192), ((2, 0, 0), qLit 5 1152)], by decide⟩, ⟨[((0, 0, 0), qLit 343 48), ((1, 0, 0), qLit (-35) 48)], by decide⟩, ⟨[((0, 0, 0), qLit 245 16), ((1, 0, 0), qLit (-25) 48)], by decide⟩, ⟨[((0, 0, 0), qLit 175 12)], by decide⟩, ⟨[((0, 0, 0), qLit 125 24)], by decide⟩] := by decide
  rw [a2]
  decide

/-- **Column 5 (All `r`, Divisor-Sum Basis):**
    `F_{r, 5} = C_5^{(r+1)} + (1/2) β₅² Σ₁ - (5/4) θΣ₁ + (9/8) Σ₃`.
    Notice `(1/2) β₅² = (10r + 7)² / 8` and the weight-4 terms `-5/4 θΣ₁ + 9/8 Σ₃` are `r`-invariant! -/
theorem column5_divisor_all_r (r : RatQ) :
    masterFormula r 5 =
      QMod.add
        (QMod.add
          (QMod.add
            (QMod.smulQ (fussCatalan r 5) QMod.one)
            (QMod.smulQ (RatQ.ofFrac 1 2 * betaK r 5 ^ 2) Sigma1))
          (QMod.smulQ (RatQ.ofFrac (-5) 4) tSigma1))
        (QMod.smulQ (RatQ.ofFrac 9 8) Sigma3) := by
  have heis : masterFormula r 5 = PolyQMod.eval col5EisPoly r := by
    rw [column5_eisenstein_all_r r]
    unfold col5EisPoly
    rw [← betaPoly_pow_5_4, ← betaPoly_pow_5_2,
        PolyQMod.eval_add, PolyQMod.eval_add, eval_betaTerm, eval_betaTerm, PolyQMod.eval_const]
  have hpoly : col5EisPoly = col5DivPoly := col5_eis_eq.trans col5_div_eq.symm
  rw [heis, hpoly]
  unfold col5DivPoly
  rw [← fussCatalanPoly_5_eq, ← betaPoly_pow_5_2,
      PolyQMod.eval_add, PolyQMod.eval_add, PolyQMod.eval_add,
      eval_fussCatalanPoly, eval_betaTerm, PolyQMod.eval_const, PolyQMod.eval_const]

/-- Weight-4 homogeneous Eisenstein polynomial for `k = 6`: `(1/192) E₂² + (1/2880) E₄`. -/
def k6Wt4Eis : QMod :=
  QMod.add (QMod.mono (2, 0, 0) (RatQ.ofFrac 1 192)) (QMod.mono (0, 1, 0) (RatQ.ofFrac 1 2880))

/-- **Column 6 (All `r`, Eisenstein Basis):**
    `F_{r, 6} = (1/720) β₆⁵ - (1/144) β₆³ E₂ + β₆ ((1/192) E₂² + (1/2880) E₄)`. -/
theorem column6_eisenstein_all_r (r : RatQ) :
    masterFormula r 6 =
      QMod.add
        (QMod.add
          (QMod.smulQ (RatQ.ofFrac 1 720 * betaK r 6 ^ 5) QMod.one)
          (QMod.smulQ (RatQ.ofFrac (-1) 144 * betaK r 6 ^ 3) QMod.E2))
        (QMod.smulQ (betaK r 6 ^ 1) k6Wt4Eis) := by
  have hpoly : PolyQMod.masterFormulaPoly 6 =
      PolyQMod.add
        (PolyQMod.add
          (PolyQMod.smulQ (RatQ.ofFrac 1 720) (PolyQMod.smulQMod QMod.one (PolyQMod.pow (PolyQMod.betaPoly 6) 5)))
          (PolyQMod.smulQ (RatQ.ofFrac (-1) 144) (PolyQMod.smulQMod QMod.E2 (PolyQMod.pow (PolyQMod.betaPoly 6) 3))))
        (PolyQMod.smulQ 1 (PolyQMod.smulQMod k6Wt4Eis (PolyQMod.pow (PolyQMod.betaPoly 6) 1))) := by
    decide
  rw [← PolyQMod.eval_masterFormulaPoly 6 r, hpoly, PolyQMod.eval_add, PolyQMod.eval_add,
      eval_betaTerm, eval_betaTerm, eval_betaTerm, RatQ.one_mul]

/-- **Column 6 (All `r`, Divisor-Sum Basis):**
    `F_{r, 6} = C_6^{(r+1)} + (1/6) β₆³ Σ₁ - (3/2) β₆ θΣ₁ + (4/3) β₆ Σ₃`. -/
theorem column6_divisor_all_r (r : RatQ) :
    masterFormula r 6 =
      QMod.add
        (QMod.add
          (QMod.add
            (QMod.smulQ (fussCatalan r 6) QMod.one)
            (QMod.smulQ (RatQ.ofFrac 1 6 * betaK r 6 ^ 3) Sigma1))
          (QMod.smulQ (RatQ.ofFrac (-3) 2 * betaK r 6 ^ 1) tSigma1))
        (QMod.smulQ (RatQ.ofFrac 4 3 * betaK r 6 ^ 1) Sigma3) := by
  have hpoly : PolyQMod.masterFormulaPoly 6 =
      PolyQMod.add
        (PolyQMod.add
          (PolyQMod.add
            (fussCatalanPoly 6)
            (PolyQMod.smulQ (RatQ.ofFrac 1 6) (PolyQMod.smulQMod Sigma1 (PolyQMod.pow (PolyQMod.betaPoly 6) 3))))
          (PolyQMod.smulQ (RatQ.ofFrac (-3) 2) (PolyQMod.smulQMod tSigma1 (PolyQMod.pow (PolyQMod.betaPoly 6) 1))))
        (PolyQMod.smulQ (RatQ.ofFrac 4 3) (PolyQMod.smulQMod Sigma3 (PolyQMod.pow (PolyQMod.betaPoly 6) 1))) := by
    decide
  rw [← PolyQMod.eval_masterFormulaPoly 6 r, hpoly, PolyQMod.eval_add, PolyQMod.eval_add,
      PolyQMod.eval_add, eval_fussCatalanPoly, eval_betaTerm, eval_betaTerm, eval_betaTerm]

/-- Weight-4 homogeneous Eisenstein polynomial for `k = 7`: `(7/2304) E₂² + (1/5760) E₄`. -/
def k7Wt4Eis : QMod :=
  QMod.add (QMod.mono (2, 0, 0) (RatQ.ofFrac 7 2304)) (QMod.mono (0, 1, 0) (RatQ.ofFrac 1 5760))

/-- Weight-6 homogeneous Eisenstein polynomial for `k = 7`:
    `-(49/82944) E₂³ - (7/69120) E₂ E₄ - (1/181440) E₆`. -/
def k7Wt6Eis : QMod :=
  QMod.add
    (QMod.add
      (QMod.mono (3, 0, 0) (RatQ.ofFrac (-49) 82944))
      (QMod.mono (1, 1, 0) (RatQ.ofFrac (-7) 69120)))
    (QMod.mono (0, 0, 1) (RatQ.ofFrac (-1) 181440))

private def k7Wt6Eis_lit : QMod :=
  ⟨[((0, 0, 1), qLit (-1) 181440), ((1, 1, 0), qLit (-7) 69120), ((3, 0, 0), qLit (-49) 82944)], by decide⟩

private theorem k7Wt6Eis_eq_lit : k7Wt6Eis = k7Wt6Eis_lit := by
  unfold k7Wt6Eis
  have q1 : RatQ.ofFrac (-49) 82944 = qLit (-49) 82944 := by decide
  have q2 : RatQ.ofFrac (-7) 69120 = qLit (-7) 69120 := by decide
  have q3 : RatQ.ofFrac (-1) 181440 = qLit (-1) 181440 := by decide
  rw [q1, q2, q3]; decide

/-- **Column 7 (All `r`, Eisenstein Basis):**
    `F_{r, 7} = (1/5040) β₇⁶ - (1/576) β₇⁴ E₂ + β₇² ((7/2304) E₂² + (1/5760) E₄) + k7Wt6Eis`. -/
theorem column7_eisenstein_all_r (r : RatQ) :
    masterFormula r 7 =
      QMod.add
        (QMod.add
          (QMod.add
            (QMod.smulQ (RatQ.ofFrac 1 5040 * betaK r 7 ^ 6) QMod.one)
            (QMod.smulQ (RatQ.ofFrac (-1) 576 * betaK r 7 ^ 4) QMod.E2))
          (QMod.smulQ (betaK r 7 ^ 2) k7Wt4Eis))
        k7Wt6Eis := by
  unfold masterFormula; dsimp only
  rw [CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_succ,
      CommQAlg.finSum_zero, CommQAlg.zero_add,
      psiCoeff_7_0, psiCoeff_7_1, psiCoeff_7_2, psiCoeff_7_3]
  have h0 : QMod.smulQ (betaK r 7 ^ 6 * RatQ.inv (RatQ.ofNat (7 * fact 6))) psi_7_0 =
      QMod.smulQ (RatQ.ofFrac 1 5040 * betaK r 7 ^ 6) QMod.one := by
    have hf6 : 7 * fact 6 = 5040 := by decide
    have hc : RatQ.inv (RatQ.ofNat (7 * fact 6)) = RatQ.ofFrac 1 5040 := by rw [hf6]; decide
    rw [hc, RatQ.mul_comm]; rfl
  have h1 : QMod.smulQ (betaK r 7 ^ 4 * RatQ.inv (RatQ.ofNat (7 * fact 4))) psi_7_1 =
      QMod.smulQ (RatQ.ofFrac (-1) 576 * betaK r 7 ^ 4) QMod.E2 := by
    have hf4 : 7 * fact 4 = 168 := by decide
    have hc : QMod.smulQ (RatQ.inv (RatQ.ofNat (7 * fact 4))) psi_7_1 =
        QMod.smulQ (RatQ.ofFrac (-1) 576) QMod.E2 := by rw [hf4]; decide
    rw [QMod.mul_smulQ, hc, ← QMod.mul_smulQ, RatQ.mul_comm]
  have h2 : QMod.smulQ (betaK r 7 ^ 2 * RatQ.inv (RatQ.ofNat (7 * fact 2))) psi_7_2 =
      QMod.smulQ (betaK r 7 ^ 2) k7Wt4Eis := by
    have hf2 : 7 * fact 2 = 14 := by decide
    have hc : QMod.smulQ (RatQ.inv (RatQ.ofNat (7 * fact 2))) psi_7_2 = k7Wt4Eis := by rw [hf2]; decide
    rw [QMod.mul_smulQ, hc]
  have h3 : QMod.smulQ (betaK r 7 ^ 0 * RatQ.inv (RatQ.ofNat (7 * fact 0))) psi_7_3 =
      k7Wt6Eis := by
    have hpow0 : betaK r 7 ^ 0 = 1 := rfl
    have hc : RatQ.inv (RatQ.ofNat (7 * fact 0)) = qLit 1 7 := by decide
    have hsm : QMod.smulQ (qLit 1 7) psi_7_3 = k7Wt6Eis_lit := by decide
    rw [hpow0, RatQ.one_mul, hc, hsm, ← k7Wt6Eis_eq_lit]
  change QMod.add (QMod.add (QMod.add _ _) _) _ = _
  rw [h0, h1, h2, h3]

private def col7EisPoly : PolyQMod :=
  PolyQMod.add
    (PolyQMod.add
      (PolyQMod.add
        (PolyQMod.smulQ (RatQ.ofFrac 1 5040) (PolyQMod.smulQMod QMod.one betaPow_7_6))
        (PolyQMod.smulQ (RatQ.ofFrac (-1) 576) (PolyQMod.smulQMod QMod.E2 betaPow_7_4)))
      (PolyQMod.smulQ 1 (PolyQMod.smulQMod k7Wt4Eis betaPow_7_2)))
    (PolyQMod.const k7Wt6Eis)

private def col7DivPoly : PolyQMod :=
  PolyQMod.add
    (PolyQMod.add
      (PolyQMod.add
        (PolyQMod.add
          (PolyQMod.add
            (PolyQMod.add
              fcPoly_7_lit
              (PolyQMod.smulQ (RatQ.ofFrac 1 24) (PolyQMod.smulQMod Sigma1 betaPow_7_4)))
            (PolyQMod.smulQ (RatQ.ofFrac (-7) 8) (PolyQMod.smulQMod tSigma1 betaPow_7_2)))
          (PolyQMod.smulQ (RatQ.ofFrac 37 48) (PolyQMod.smulQMod Sigma3 betaPow_7_2)))
        (PolyQMod.const (QMod.smulQ (RatQ.ofFrac 49 48) t2Sigma1)))
      (PolyQMod.const (QMod.smulQ (RatQ.ofFrac (-259) 192) tSigma3)))
    (PolyQMod.const (QMod.smulQ (RatQ.ofFrac 45 128) Sigma5))

private def col7_canon : PolyQMod := [⟨[((0, 0, 0), qLit 59049 35840), ((0, 0, 1), qLit (-1) 181440), ((0, 1, 0), qLit 9 2560), ((1, 0, 0), qLit (-729) 1024), ((1, 1, 0), qLit (-7) 69120), ((2, 0, 0), qLit 63 1024), ((3, 0, 0), qLit (-49) 82944)], by decide⟩, ⟨[((0, 0, 0), qLit 19683 1280), ((0, 1, 0), qLit 7 640), ((1, 0, 0), qLit (-567) 128), ((2, 0, 0), qLit 49 256)], by decide⟩, ⟨[((0, 0, 0), qLit 15309 256), ((0, 1, 0), qLit 49 5760), ((1, 0, 0), qLit (-1323) 128), ((2, 0, 0), qLit 343 2304)], by decide⟩, ⟨[((0, 0, 0), qLit 3969 32), ((1, 0, 0), qLit (-343) 32)], by decide⟩, ⟨[((0, 0, 0), qLit 9261 64), ((1, 0, 0), qLit (-2401) 576)], by decide⟩, ⟨[((0, 0, 0), qLit 7203 80)], by decide⟩, ⟨[((0, 0, 0), qLit 16807 720)], by decide⟩]
private theorem col7_eis_eq : col7EisPoly = col7_canon := by
  unfold col7EisPoly
  have t0 : PolyQMod.smulQ (RatQ.ofFrac 1 5040) (PolyQMod.smulQMod QMod.one betaPow_7_6) = [⟨[((0, 0, 0), qLit 59049 35840)], by decide⟩, ⟨[((0, 0, 0), qLit 19683 1280)], by decide⟩, ⟨[((0, 0, 0), qLit 15309 256)], by decide⟩, ⟨[((0, 0, 0), qLit 3969 32)], by decide⟩, ⟨[((0, 0, 0), qLit 9261 64)], by decide⟩, ⟨[((0, 0, 0), qLit 7203 80)], by decide⟩, ⟨[((0, 0, 0), qLit 16807 720)], by decide⟩] := by decide
  have t1 : PolyQMod.smulQ (RatQ.ofFrac (-1) 576) (PolyQMod.smulQMod QMod.E2 betaPow_7_4) = [⟨[((1, 0, 0), qLit (-729) 1024)], by decide⟩, ⟨[((1, 0, 0), qLit (-567) 128)], by decide⟩, ⟨[((1, 0, 0), qLit (-1323) 128)], by decide⟩, ⟨[((1, 0, 0), qLit (-343) 32)], by decide⟩, ⟨[((1, 0, 0), qLit (-2401) 576)], by decide⟩] := by decide
  have t2 : PolyQMod.smulQ 1 (PolyQMod.smulQMod k7Wt4Eis betaPow_7_2) = [⟨[((0, 1, 0), qLit 9 2560), ((2, 0, 0), qLit 63 1024)], by decide⟩, ⟨[((0, 1, 0), qLit 7 640), ((2, 0, 0), qLit 49 256)], by decide⟩, ⟨[((0, 1, 0), qLit 49 5760), ((2, 0, 0), qLit 343 2304)], by decide⟩] := by decide
  have t3 : PolyQMod.const k7Wt6Eis = [⟨[((0, 0, 1), qLit (-1) 181440), ((1, 1, 0), qLit (-7) 69120), ((3, 0, 0), qLit (-49) 82944)], by decide⟩] := by decide
  rw [t0, t1, t2, t3]
  have a1 : PolyQMod.add ([⟨[((0, 0, 0), qLit 59049 35840)], by decide⟩, ⟨[((0, 0, 0), qLit 19683 1280)], by decide⟩, ⟨[((0, 0, 0), qLit 15309 256)], by decide⟩, ⟨[((0, 0, 0), qLit 3969 32)], by decide⟩, ⟨[((0, 0, 0), qLit 9261 64)], by decide⟩, ⟨[((0, 0, 0), qLit 7203 80)], by decide⟩, ⟨[((0, 0, 0), qLit 16807 720)], by decide⟩]) ([⟨[((1, 0, 0), qLit (-729) 1024)], by decide⟩, ⟨[((1, 0, 0), qLit (-567) 128)], by decide⟩, ⟨[((1, 0, 0), qLit (-1323) 128)], by decide⟩, ⟨[((1, 0, 0), qLit (-343) 32)], by decide⟩, ⟨[((1, 0, 0), qLit (-2401) 576)], by decide⟩]) = [⟨[((0, 0, 0), qLit 59049 35840), ((1, 0, 0), qLit (-729) 1024)], by decide⟩, ⟨[((0, 0, 0), qLit 19683 1280), ((1, 0, 0), qLit (-567) 128)], by decide⟩, ⟨[((0, 0, 0), qLit 15309 256), ((1, 0, 0), qLit (-1323) 128)], by decide⟩, ⟨[((0, 0, 0), qLit 3969 32), ((1, 0, 0), qLit (-343) 32)], by decide⟩, ⟨[((0, 0, 0), qLit 9261 64), ((1, 0, 0), qLit (-2401) 576)], by decide⟩, ⟨[((0, 0, 0), qLit 7203 80)], by decide⟩, ⟨[((0, 0, 0), qLit 16807 720)], by decide⟩] := by decide
  rw [a1]
  have a2 : PolyQMod.add ([⟨[((0, 0, 0), qLit 59049 35840), ((1, 0, 0), qLit (-729) 1024)], by decide⟩, ⟨[((0, 0, 0), qLit 19683 1280), ((1, 0, 0), qLit (-567) 128)], by decide⟩, ⟨[((0, 0, 0), qLit 15309 256), ((1, 0, 0), qLit (-1323) 128)], by decide⟩, ⟨[((0, 0, 0), qLit 3969 32), ((1, 0, 0), qLit (-343) 32)], by decide⟩, ⟨[((0, 0, 0), qLit 9261 64), ((1, 0, 0), qLit (-2401) 576)], by decide⟩, ⟨[((0, 0, 0), qLit 7203 80)], by decide⟩, ⟨[((0, 0, 0), qLit 16807 720)], by decide⟩]) ([⟨[((0, 1, 0), qLit 9 2560), ((2, 0, 0), qLit 63 1024)], by decide⟩, ⟨[((0, 1, 0), qLit 7 640), ((2, 0, 0), qLit 49 256)], by decide⟩, ⟨[((0, 1, 0), qLit 49 5760), ((2, 0, 0), qLit 343 2304)], by decide⟩]) = [⟨[((0, 0, 0), qLit 59049 35840), ((0, 1, 0), qLit 9 2560), ((1, 0, 0), qLit (-729) 1024), ((2, 0, 0), qLit 63 1024)], by decide⟩, ⟨[((0, 0, 0), qLit 19683 1280), ((0, 1, 0), qLit 7 640), ((1, 0, 0), qLit (-567) 128), ((2, 0, 0), qLit 49 256)], by decide⟩, ⟨[((0, 0, 0), qLit 15309 256), ((0, 1, 0), qLit 49 5760), ((1, 0, 0), qLit (-1323) 128), ((2, 0, 0), qLit 343 2304)], by decide⟩, ⟨[((0, 0, 0), qLit 3969 32), ((1, 0, 0), qLit (-343) 32)], by decide⟩, ⟨[((0, 0, 0), qLit 9261 64), ((1, 0, 0), qLit (-2401) 576)], by decide⟩, ⟨[((0, 0, 0), qLit 7203 80)], by decide⟩, ⟨[((0, 0, 0), qLit 16807 720)], by decide⟩] := by decide
  rw [a2]
  decide
private theorem col7_div_eq : col7DivPoly = col7_canon := by
  unfold col7DivPoly
  have t0 : fcPoly_7_lit = [QMod.one, ⟨[((0, 0, 0), qLit 223 20)], by decide⟩, ⟨[((0, 0, 0), qLit 2233 45)], by decide⟩, ⟨[((0, 0, 0), qLit 1813 16)], by decide⟩, ⟨[((0, 0, 0), qLit 20237 144)], by decide⟩, ⟨[((0, 0, 0), qLit 7203 80)], by decide⟩, ⟨[((0, 0, 0), qLit 16807 720)], by decide⟩] := by decide
  have t1 : PolyQMod.smulQ (RatQ.ofFrac 1 24) (PolyQMod.smulQMod Sigma1 betaPow_7_4) = [⟨[((0, 0, 0), qLit 729 1024), ((1, 0, 0), qLit (-729) 1024)], by decide⟩, ⟨[((0, 0, 0), qLit 567 128), ((1, 0, 0), qLit (-567) 128)], by decide⟩, ⟨[((0, 0, 0), qLit 1323 128), ((1, 0, 0), qLit (-1323) 128)], by decide⟩, ⟨[((0, 0, 0), qLit 343 32), ((1, 0, 0), qLit (-343) 32)], by decide⟩, ⟨[((0, 0, 0), qLit 2401 576), ((1, 0, 0), qLit (-2401) 576)], by decide⟩] := by decide
  have t2 : PolyQMod.smulQ (RatQ.ofFrac (-7) 8) (PolyQMod.smulQMod tSigma1 betaPow_7_2) = [⟨[((0, 1, 0), qLit (-63) 1024), ((2, 0, 0), qLit 63 1024)], by decide⟩, ⟨[((0, 1, 0), qLit (-49) 256), ((2, 0, 0), qLit 49 256)], by decide⟩, ⟨[((0, 1, 0), qLit (-343) 2304), ((2, 0, 0), qLit 343 2304)], by decide⟩] := by decide
  have t3 : PolyQMod.smulQ (RatQ.ofFrac 37 48) (PolyQMod.smulQMod Sigma3 betaPow_7_2) = [⟨[((0, 0, 0), qLit (-333) 5120), ((0, 1, 0), qLit 333 5120)], by decide⟩, ⟨[((0, 0, 0), qLit (-259) 1280), ((0, 1, 0), qLit 259 1280)], by decide⟩, ⟨[((0, 0, 0), qLit (-1813) 11520), ((0, 1, 0), qLit 1813 11520)], by decide⟩] := by decide
  have t4 : PolyQMod.const (QMod.smulQ (RatQ.ofFrac 49 48) t2Sigma1) = [⟨[((0, 0, 1), qLit (-49) 41472), ((1, 1, 0), qLit 49 27648), ((3, 0, 0), qLit (-49) 82944)], by decide⟩] := by decide
  have t5 : PolyQMod.const (QMod.smulQ (RatQ.ofFrac (-259) 192) tSigma3) = [⟨[((0, 0, 1), qLit 259 138240), ((1, 1, 0), qLit (-259) 138240)], by decide⟩] := by decide
  have t6 : PolyQMod.const (QMod.smulQ (RatQ.ofFrac 45 128) Sigma5) = [⟨[((0, 0, 0), qLit 5 7168), ((0, 0, 1), qLit (-5) 7168)], by decide⟩] := by decide
  rw [t0, t1, t2, t3, t4, t5, t6]
  have a1 : PolyQMod.add ([QMod.one, ⟨[((0, 0, 0), qLit 223 20)], by decide⟩, ⟨[((0, 0, 0), qLit 2233 45)], by decide⟩, ⟨[((0, 0, 0), qLit 1813 16)], by decide⟩, ⟨[((0, 0, 0), qLit 20237 144)], by decide⟩, ⟨[((0, 0, 0), qLit 7203 80)], by decide⟩, ⟨[((0, 0, 0), qLit 16807 720)], by decide⟩]) ([⟨[((0, 0, 0), qLit 729 1024), ((1, 0, 0), qLit (-729) 1024)], by decide⟩, ⟨[((0, 0, 0), qLit 567 128), ((1, 0, 0), qLit (-567) 128)], by decide⟩, ⟨[((0, 0, 0), qLit 1323 128), ((1, 0, 0), qLit (-1323) 128)], by decide⟩, ⟨[((0, 0, 0), qLit 343 32), ((1, 0, 0), qLit (-343) 32)], by decide⟩, ⟨[((0, 0, 0), qLit 2401 576), ((1, 0, 0), qLit (-2401) 576)], by decide⟩]) = [⟨[((0, 0, 0), qLit 1753 1024), ((1, 0, 0), qLit (-729) 1024)], by decide⟩, ⟨[((0, 0, 0), qLit 9971 640), ((1, 0, 0), qLit (-567) 128)], by decide⟩, ⟨[((0, 0, 0), qLit 345359 5760), ((1, 0, 0), qLit (-1323) 128)], by decide⟩, ⟨[((0, 0, 0), qLit 3969 32), ((1, 0, 0), qLit (-343) 32)], by decide⟩, ⟨[((0, 0, 0), qLit 9261 64), ((1, 0, 0), qLit (-2401) 576)], by decide⟩, ⟨[((0, 0, 0), qLit 7203 80)], by decide⟩, ⟨[((0, 0, 0), qLit 16807 720)], by decide⟩] := by decide
  rw [a1]
  have a2 : PolyQMod.add ([⟨[((0, 0, 0), qLit 1753 1024), ((1, 0, 0), qLit (-729) 1024)], by decide⟩, ⟨[((0, 0, 0), qLit 9971 640), ((1, 0, 0), qLit (-567) 128)], by decide⟩, ⟨[((0, 0, 0), qLit 345359 5760), ((1, 0, 0), qLit (-1323) 128)], by decide⟩, ⟨[((0, 0, 0), qLit 3969 32), ((1, 0, 0), qLit (-343) 32)], by decide⟩, ⟨[((0, 0, 0), qLit 9261 64), ((1, 0, 0), qLit (-2401) 576)], by decide⟩, ⟨[((0, 0, 0), qLit 7203 80)], by decide⟩, ⟨[((0, 0, 0), qLit 16807 720)], by decide⟩]) ([⟨[((0, 1, 0), qLit (-63) 1024), ((2, 0, 0), qLit 63 1024)], by decide⟩, ⟨[((0, 1, 0), qLit (-49) 256), ((2, 0, 0), qLit 49 256)], by decide⟩, ⟨[((0, 1, 0), qLit (-343) 2304), ((2, 0, 0), qLit 343 2304)], by decide⟩]) = [⟨[((0, 0, 0), qLit 1753 1024), ((0, 1, 0), qLit (-63) 1024), ((1, 0, 0), qLit (-729) 1024), ((2, 0, 0), qLit 63 1024)], by decide⟩, ⟨[((0, 0, 0), qLit 9971 640), ((0, 1, 0), qLit (-49) 256), ((1, 0, 0), qLit (-567) 128), ((2, 0, 0), qLit 49 256)], by decide⟩, ⟨[((0, 0, 0), qLit 345359 5760), ((0, 1, 0), qLit (-343) 2304), ((1, 0, 0), qLit (-1323) 128), ((2, 0, 0), qLit 343 2304)], by decide⟩, ⟨[((0, 0, 0), qLit 3969 32), ((1, 0, 0), qLit (-343) 32)], by decide⟩, ⟨[((0, 0, 0), qLit 9261 64), ((1, 0, 0), qLit (-2401) 576)], by decide⟩, ⟨[((0, 0, 0), qLit 7203 80)], by decide⟩, ⟨[((0, 0, 0), qLit 16807 720)], by decide⟩] := by decide
  rw [a2]
  have a3 : PolyQMod.add ([⟨[((0, 0, 0), qLit 1753 1024), ((0, 1, 0), qLit (-63) 1024), ((1, 0, 0), qLit (-729) 1024), ((2, 0, 0), qLit 63 1024)], by decide⟩, ⟨[((0, 0, 0), qLit 9971 640), ((0, 1, 0), qLit (-49) 256), ((1, 0, 0), qLit (-567) 128), ((2, 0, 0), qLit 49 256)], by decide⟩, ⟨[((0, 0, 0), qLit 345359 5760), ((0, 1, 0), qLit (-343) 2304), ((1, 0, 0), qLit (-1323) 128), ((2, 0, 0), qLit 343 2304)], by decide⟩, ⟨[((0, 0, 0), qLit 3969 32), ((1, 0, 0), qLit (-343) 32)], by decide⟩, ⟨[((0, 0, 0), qLit 9261 64), ((1, 0, 0), qLit (-2401) 576)], by decide⟩, ⟨[((0, 0, 0), qLit 7203 80)], by decide⟩, ⟨[((0, 0, 0), qLit 16807 720)], by decide⟩]) ([⟨[((0, 0, 0), qLit (-333) 5120), ((0, 1, 0), qLit 333 5120)], by decide⟩, ⟨[((0, 0, 0), qLit (-259) 1280), ((0, 1, 0), qLit 259 1280)], by decide⟩, ⟨[((0, 0, 0), qLit (-1813) 11520), ((0, 1, 0), qLit 1813 11520)], by decide⟩]) = [⟨[((0, 0, 0), qLit 527 320), ((0, 1, 0), qLit 9 2560), ((1, 0, 0), qLit (-729) 1024), ((2, 0, 0), qLit 63 1024)], by decide⟩, ⟨[((0, 0, 0), qLit 19683 1280), ((0, 1, 0), qLit 7 640), ((1, 0, 0), qLit (-567) 128), ((2, 0, 0), qLit 49 256)], by decide⟩, ⟨[((0, 0, 0), qLit 15309 256), ((0, 1, 0), qLit 49 5760), ((1, 0, 0), qLit (-1323) 128), ((2, 0, 0), qLit 343 2304)], by decide⟩, ⟨[((0, 0, 0), qLit 3969 32), ((1, 0, 0), qLit (-343) 32)], by decide⟩, ⟨[((0, 0, 0), qLit 9261 64), ((1, 0, 0), qLit (-2401) 576)], by decide⟩, ⟨[((0, 0, 0), qLit 7203 80)], by decide⟩, ⟨[((0, 0, 0), qLit 16807 720)], by decide⟩] := by decide
  rw [a3]
  have a4 : PolyQMod.add ([⟨[((0, 0, 0), qLit 527 320), ((0, 1, 0), qLit 9 2560), ((1, 0, 0), qLit (-729) 1024), ((2, 0, 0), qLit 63 1024)], by decide⟩, ⟨[((0, 0, 0), qLit 19683 1280), ((0, 1, 0), qLit 7 640), ((1, 0, 0), qLit (-567) 128), ((2, 0, 0), qLit 49 256)], by decide⟩, ⟨[((0, 0, 0), qLit 15309 256), ((0, 1, 0), qLit 49 5760), ((1, 0, 0), qLit (-1323) 128), ((2, 0, 0), qLit 343 2304)], by decide⟩, ⟨[((0, 0, 0), qLit 3969 32), ((1, 0, 0), qLit (-343) 32)], by decide⟩, ⟨[((0, 0, 0), qLit 9261 64), ((1, 0, 0), qLit (-2401) 576)], by decide⟩, ⟨[((0, 0, 0), qLit 7203 80)], by decide⟩, ⟨[((0, 0, 0), qLit 16807 720)], by decide⟩]) ([⟨[((0, 0, 1), qLit (-49) 41472), ((1, 1, 0), qLit 49 27648), ((3, 0, 0), qLit (-49) 82944)], by decide⟩]) = [⟨[((0, 0, 0), qLit 527 320), ((0, 0, 1), qLit (-49) 41472), ((0, 1, 0), qLit 9 2560), ((1, 0, 0), qLit (-729) 1024), ((1, 1, 0), qLit 49 27648), ((2, 0, 0), qLit 63 1024), ((3, 0, 0), qLit (-49) 82944)], by decide⟩, ⟨[((0, 0, 0), qLit 19683 1280), ((0, 1, 0), qLit 7 640), ((1, 0, 0), qLit (-567) 128), ((2, 0, 0), qLit 49 256)], by decide⟩, ⟨[((0, 0, 0), qLit 15309 256), ((0, 1, 0), qLit 49 5760), ((1, 0, 0), qLit (-1323) 128), ((2, 0, 0), qLit 343 2304)], by decide⟩, ⟨[((0, 0, 0), qLit 3969 32), ((1, 0, 0), qLit (-343) 32)], by decide⟩, ⟨[((0, 0, 0), qLit 9261 64), ((1, 0, 0), qLit (-2401) 576)], by decide⟩, ⟨[((0, 0, 0), qLit 7203 80)], by decide⟩, ⟨[((0, 0, 0), qLit 16807 720)], by decide⟩] := by decide
  rw [a4]
  have a5 : PolyQMod.add ([⟨[((0, 0, 0), qLit 527 320), ((0, 0, 1), qLit (-49) 41472), ((0, 1, 0), qLit 9 2560), ((1, 0, 0), qLit (-729) 1024), ((1, 1, 0), qLit 49 27648), ((2, 0, 0), qLit 63 1024), ((3, 0, 0), qLit (-49) 82944)], by decide⟩, ⟨[((0, 0, 0), qLit 19683 1280), ((0, 1, 0), qLit 7 640), ((1, 0, 0), qLit (-567) 128), ((2, 0, 0), qLit 49 256)], by decide⟩, ⟨[((0, 0, 0), qLit 15309 256), ((0, 1, 0), qLit 49 5760), ((1, 0, 0), qLit (-1323) 128), ((2, 0, 0), qLit 343 2304)], by decide⟩, ⟨[((0, 0, 0), qLit 3969 32), ((1, 0, 0), qLit (-343) 32)], by decide⟩, ⟨[((0, 0, 0), qLit 9261 64), ((1, 0, 0), qLit (-2401) 576)], by decide⟩, ⟨[((0, 0, 0), qLit 7203 80)], by decide⟩, ⟨[((0, 0, 0), qLit 16807 720)], by decide⟩]) ([⟨[((0, 0, 1), qLit 259 138240), ((1, 1, 0), qLit (-259) 138240)], by decide⟩]) = [⟨[((0, 0, 0), qLit 527 320), ((0, 0, 1), qLit 287 414720), ((0, 1, 0), qLit 9 2560), ((1, 0, 0), qLit (-729) 1024), ((1, 1, 0), qLit (-7) 69120), ((2, 0, 0), qLit 63 1024), ((3, 0, 0), qLit (-49) 82944)], by decide⟩, ⟨[((0, 0, 0), qLit 19683 1280), ((0, 1, 0), qLit 7 640), ((1, 0, 0), qLit (-567) 128), ((2, 0, 0), qLit 49 256)], by decide⟩, ⟨[((0, 0, 0), qLit 15309 256), ((0, 1, 0), qLit 49 5760), ((1, 0, 0), qLit (-1323) 128), ((2, 0, 0), qLit 343 2304)], by decide⟩, ⟨[((0, 0, 0), qLit 3969 32), ((1, 0, 0), qLit (-343) 32)], by decide⟩, ⟨[((0, 0, 0), qLit 9261 64), ((1, 0, 0), qLit (-2401) 576)], by decide⟩, ⟨[((0, 0, 0), qLit 7203 80)], by decide⟩, ⟨[((0, 0, 0), qLit 16807 720)], by decide⟩] := by decide
  rw [a5]
  decide

/-- **Column 7 (All `r`, Divisor-Sum Basis):**
    `F_{r, 7} = C_7^{(r+1)} + (1/24) β₇⁴ Σ₁ - (7/8) β₇² θΣ₁ + (37/48) β₇² Σ₃
                + (49/48) θ²Σ₁ - (259/192) θΣ₃ + (45/128) Σ₅`. -/
theorem column7_divisor_all_r (r : RatQ) :
    masterFormula r 7 =
      QMod.add
        (QMod.add
          (QMod.add
            (QMod.add
              (QMod.add
                (QMod.add
                  (QMod.smulQ (fussCatalan r 7) QMod.one)
                  (QMod.smulQ (RatQ.ofFrac 1 24 * betaK r 7 ^ 4) Sigma1))
                (QMod.smulQ (RatQ.ofFrac (-7) 8 * betaK r 7 ^ 2) tSigma1))
              (QMod.smulQ (RatQ.ofFrac 37 48 * betaK r 7 ^ 2) Sigma3))
            (QMod.smulQ (RatQ.ofFrac 49 48) t2Sigma1))
          (QMod.smulQ (RatQ.ofFrac (-259) 192) tSigma3))
        (QMod.smulQ (RatQ.ofFrac 45 128) Sigma5) := by
  have heis : masterFormula r 7 = PolyQMod.eval col7EisPoly r := by
    rw [column7_eisenstein_all_r r]
    unfold col7EisPoly
    rw [← betaPoly_pow_7_6, ← betaPoly_pow_7_4, ← betaPoly_pow_7_2,
        PolyQMod.eval_add, PolyQMod.eval_add, PolyQMod.eval_add,
        eval_betaTerm, eval_betaTerm, eval_betaTerm, RatQ.one_mul, PolyQMod.eval_const]
  have hpoly : col7EisPoly = col7DivPoly := col7_eis_eq.trans col7_div_eq.symm
  rw [heis, hpoly]
  unfold col7DivPoly
  rw [← fussCatalanPoly_7_eq, ← betaPoly_pow_7_4, ← betaPoly_pow_7_2,
      PolyQMod.eval_add, PolyQMod.eval_add, PolyQMod.eval_add, PolyQMod.eval_add,
      PolyQMod.eval_add, PolyQMod.eval_add, eval_fussCatalanPoly,
      eval_betaTerm, eval_betaTerm, eval_betaTerm,
      PolyQMod.eval_const, PolyQMod.eval_const, PolyQMod.eval_const]

/-- Weight-4 homogeneous Eisenstein polynomial for `k = 8`: `(1/864) E₂² + (1/17280) E₄`. -/
def k8Wt4Eis : QMod :=
  QMod.add (QMod.mono (2, 0, 0) (RatQ.ofFrac 1 864)) (QMod.mono (0, 1, 0) (RatQ.ofFrac 1 17280))

/-- Weight-6 homogeneous Eisenstein polynomial for `k = 8`:
    `-(1/1296) E₂³ - (1/8640) E₂ E₄ - (1/181440) E₆`. -/
def k8Wt6Eis : QMod :=
  QMod.add
    (QMod.add
      (QMod.mono (3, 0, 0) (RatQ.ofFrac (-1) 1296))
      (QMod.mono (1, 1, 0) (RatQ.ofFrac (-1) 8640)))
    (QMod.mono (0, 0, 1) (RatQ.ofFrac (-1) 181440))

/-- **Column 8 (All `r`, Eisenstein Basis):**
    `F_{r, 8} = (1/40320) β₈⁷ - (1/2880) β₈⁵ E₂ + β₈³ k8Wt4Eis + β₈ k8Wt6Eis`. -/
theorem column8_eisenstein_all_r (r : RatQ) :
    masterFormula r 8 =
      QMod.add
        (QMod.add
          (QMod.add
            (QMod.smulQ (RatQ.ofFrac 1 40320 * betaK r 8 ^ 7) QMod.one)
            (QMod.smulQ (RatQ.ofFrac (-1) 2880 * betaK r 8 ^ 5) QMod.E2))
          (QMod.smulQ (betaK r 8 ^ 3) k8Wt4Eis))
        (QMod.smulQ (betaK r 8 ^ 1) k8Wt6Eis) := by
  unfold masterFormula; dsimp only
  rw [CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_succ,
      CommQAlg.finSum_zero, CommQAlg.zero_add,
      psiCoeff_8_0, psiCoeff_8_1, psiCoeff_8_2, psiCoeff_8_3]
  have h0 : QMod.smulQ (betaK r 8 ^ 7 * RatQ.inv (RatQ.ofNat (8 * fact 7))) psi_8_0 =
      QMod.smulQ (RatQ.ofFrac 1 40320 * betaK r 8 ^ 7) QMod.one := by
    have hc : RatQ.inv (RatQ.ofNat (8 * fact 7)) = RatQ.ofFrac 1 40320 := by decide
    rw [hc, RatQ.mul_comm]; rfl
  have h1 : QMod.smulQ (betaK r 8 ^ 5 * RatQ.inv (RatQ.ofNat (8 * fact 5))) psi_8_1 =
      QMod.smulQ (RatQ.ofFrac (-1) 2880 * betaK r 8 ^ 5) QMod.E2 := by
    have hc : QMod.smulQ (RatQ.inv (RatQ.ofNat (8 * fact 5))) psi_8_1 =
        QMod.smulQ (RatQ.ofFrac (-1) 2880) QMod.E2 := by decide
    rw [QMod.mul_smulQ, hc, ← QMod.mul_smulQ, RatQ.mul_comm]
  have h2 : QMod.smulQ (betaK r 8 ^ 3 * RatQ.inv (RatQ.ofNat (8 * fact 3))) psi_8_2 =
      QMod.smulQ (betaK r 8 ^ 3) k8Wt4Eis := by
    have hc : QMod.smulQ (RatQ.inv (RatQ.ofNat (8 * fact 3))) psi_8_2 = k8Wt4Eis := by decide
    rw [QMod.mul_smulQ, hc]
  have h3 : QMod.smulQ (betaK r 8 ^ 1 * RatQ.inv (RatQ.ofNat (8 * fact 1))) psi_8_3 =
      QMod.smulQ (betaK r 8 ^ 1) k8Wt6Eis := by
    have hc : QMod.smulQ (RatQ.inv (RatQ.ofNat (8 * fact 1))) psi_8_3 = k8Wt6Eis := by decide
    rw [QMod.mul_smulQ, hc]
  change QMod.add (QMod.add (QMod.add _ _) _) _ = _
  rw [h0, h1, h2, h3]

private def col8EisPoly : PolyQMod :=
  PolyQMod.add
    (PolyQMod.add
      (PolyQMod.add
        (PolyQMod.smulQ (RatQ.ofFrac 1 40320) (PolyQMod.smulQMod QMod.one betaPow_8_7))
        (PolyQMod.smulQ (RatQ.ofFrac (-1) 2880) (PolyQMod.smulQMod QMod.E2 betaPow_8_5)))
      (PolyQMod.smulQ 1 (PolyQMod.smulQMod k8Wt4Eis betaPow_8_3)))
    (PolyQMod.smulQ 1 (PolyQMod.smulQMod k8Wt6Eis betaPow_8_1))

private def col8DivPoly : PolyQMod :=
  PolyQMod.add
    (PolyQMod.add
      (PolyQMod.add
        (PolyQMod.add
          (PolyQMod.add
            (PolyQMod.add
              fcPoly_8_lit
              (PolyQMod.smulQ (RatQ.ofFrac 1 120) (PolyQMod.smulQMod Sigma1 betaPow_8_5)))
            (PolyQMod.smulQ (RatQ.ofFrac (-1) 3) (PolyQMod.smulQMod tSigma1 betaPow_8_3)))
          (PolyQMod.smulQ (RatQ.ofFrac 7 24) (PolyQMod.smulQMod Sigma3 betaPow_8_3)))
        (PolyQMod.smulQ (RatQ.ofFrac 4 3) (PolyQMod.smulQMod t2Sigma1 betaPow_8_1)))
      (PolyQMod.smulQ (RatQ.ofFrac (-7) 4) (PolyQMod.smulQMod tSigma3 betaPow_8_1)))
    (PolyQMod.smulQ (RatQ.ofFrac 9 20) (PolyQMod.smulQMod Sigma5 betaPow_8_1))

private def col8_canon : PolyQMod := [⟨[((0, 0, 0), qLit 15625 8064), ((0, 0, 1), qLit (-1) 36288), ((0, 1, 0), qLit 25 3456), ((1, 0, 0), qLit (-625) 576), ((1, 1, 0), qLit (-1) 1728), ((2, 0, 0), qLit 125 864), ((3, 0, 0), qLit (-5) 1296)], by decide⟩, ⟨[((0, 0, 0), qLit 3125 144), ((0, 0, 1), qLit (-1) 22680), ((0, 1, 0), qLit 5 144), ((1, 0, 0), qLit (-625) 72), ((1, 1, 0), qLit (-1) 1080), ((2, 0, 0), qLit 25 36), ((3, 0, 0), qLit (-1) 162)], by decide⟩, ⟨[((0, 0, 0), qLit 625 6), ((0, 1, 0), qLit 1 18), ((1, 0, 0), qLit (-250) 9), ((2, 0, 0), qLit 10 9)], by decide⟩, ⟨[((0, 0, 0), qLit 2500 9), ((0, 1, 0), qLit 4 135), ((1, 0, 0), qLit (-400) 9), ((2, 0, 0), qLit 16 27)], by decide⟩, ⟨[((0, 0, 0), qLit 4000 9), ((1, 0, 0), qLit (-320) 9)], by decide⟩, ⟨[((0, 0, 0), qLit 1280 3), ((1, 0, 0), qLit (-512) 45)], by decide⟩, ⟨[((0, 0, 0), qLit 2048 9)], by decide⟩, ⟨[((0, 0, 0), qLit 16384 315)], by decide⟩]
private theorem col8_eis_eq : col8EisPoly = col8_canon := by
  unfold col8EisPoly
  have t0 : PolyQMod.smulQ (RatQ.ofFrac 1 40320) (PolyQMod.smulQMod QMod.one betaPow_8_7) = [⟨[((0, 0, 0), qLit 15625 8064)], by decide⟩, ⟨[((0, 0, 0), qLit 3125 144)], by decide⟩, ⟨[((0, 0, 0), qLit 625 6)], by decide⟩, ⟨[((0, 0, 0), qLit 2500 9)], by decide⟩, ⟨[((0, 0, 0), qLit 4000 9)], by decide⟩, ⟨[((0, 0, 0), qLit 1280 3)], by decide⟩, ⟨[((0, 0, 0), qLit 2048 9)], by decide⟩, ⟨[((0, 0, 0), qLit 16384 315)], by decide⟩] := by decide
  have t1 : PolyQMod.smulQ (RatQ.ofFrac (-1) 2880) (PolyQMod.smulQMod QMod.E2 betaPow_8_5) = [⟨[((1, 0, 0), qLit (-625) 576)], by decide⟩, ⟨[((1, 0, 0), qLit (-625) 72)], by decide⟩, ⟨[((1, 0, 0), qLit (-250) 9)], by decide⟩, ⟨[((1, 0, 0), qLit (-400) 9)], by decide⟩, ⟨[((1, 0, 0), qLit (-320) 9)], by decide⟩, ⟨[((1, 0, 0), qLit (-512) 45)], by decide⟩] := by decide
  have t2 : PolyQMod.smulQ 1 (PolyQMod.smulQMod k8Wt4Eis betaPow_8_3) = [⟨[((0, 1, 0), qLit 25 3456), ((2, 0, 0), qLit 125 864)], by decide⟩, ⟨[((0, 1, 0), qLit 5 144), ((2, 0, 0), qLit 25 36)], by decide⟩, ⟨[((0, 1, 0), qLit 1 18), ((2, 0, 0), qLit 10 9)], by decide⟩, ⟨[((0, 1, 0), qLit 4 135), ((2, 0, 0), qLit 16 27)], by decide⟩] := by decide
  have t3 : PolyQMod.smulQ 1 (PolyQMod.smulQMod k8Wt6Eis betaPow_8_1) = [⟨[((0, 0, 1), qLit (-1) 36288), ((1, 1, 0), qLit (-1) 1728), ((3, 0, 0), qLit (-5) 1296)], by decide⟩, ⟨[((0, 0, 1), qLit (-1) 22680), ((1, 1, 0), qLit (-1) 1080), ((3, 0, 0), qLit (-1) 162)], by decide⟩] := by decide
  rw [t0, t1, t2, t3]
  have a1 : PolyQMod.add ([⟨[((0, 0, 0), qLit 15625 8064)], by decide⟩, ⟨[((0, 0, 0), qLit 3125 144)], by decide⟩, ⟨[((0, 0, 0), qLit 625 6)], by decide⟩, ⟨[((0, 0, 0), qLit 2500 9)], by decide⟩, ⟨[((0, 0, 0), qLit 4000 9)], by decide⟩, ⟨[((0, 0, 0), qLit 1280 3)], by decide⟩, ⟨[((0, 0, 0), qLit 2048 9)], by decide⟩, ⟨[((0, 0, 0), qLit 16384 315)], by decide⟩]) ([⟨[((1, 0, 0), qLit (-625) 576)], by decide⟩, ⟨[((1, 0, 0), qLit (-625) 72)], by decide⟩, ⟨[((1, 0, 0), qLit (-250) 9)], by decide⟩, ⟨[((1, 0, 0), qLit (-400) 9)], by decide⟩, ⟨[((1, 0, 0), qLit (-320) 9)], by decide⟩, ⟨[((1, 0, 0), qLit (-512) 45)], by decide⟩]) = [⟨[((0, 0, 0), qLit 15625 8064), ((1, 0, 0), qLit (-625) 576)], by decide⟩, ⟨[((0, 0, 0), qLit 3125 144), ((1, 0, 0), qLit (-625) 72)], by decide⟩, ⟨[((0, 0, 0), qLit 625 6), ((1, 0, 0), qLit (-250) 9)], by decide⟩, ⟨[((0, 0, 0), qLit 2500 9), ((1, 0, 0), qLit (-400) 9)], by decide⟩, ⟨[((0, 0, 0), qLit 4000 9), ((1, 0, 0), qLit (-320) 9)], by decide⟩, ⟨[((0, 0, 0), qLit 1280 3), ((1, 0, 0), qLit (-512) 45)], by decide⟩, ⟨[((0, 0, 0), qLit 2048 9)], by decide⟩, ⟨[((0, 0, 0), qLit 16384 315)], by decide⟩] := by decide
  rw [a1]
  have a2 : PolyQMod.add ([⟨[((0, 0, 0), qLit 15625 8064), ((1, 0, 0), qLit (-625) 576)], by decide⟩, ⟨[((0, 0, 0), qLit 3125 144), ((1, 0, 0), qLit (-625) 72)], by decide⟩, ⟨[((0, 0, 0), qLit 625 6), ((1, 0, 0), qLit (-250) 9)], by decide⟩, ⟨[((0, 0, 0), qLit 2500 9), ((1, 0, 0), qLit (-400) 9)], by decide⟩, ⟨[((0, 0, 0), qLit 4000 9), ((1, 0, 0), qLit (-320) 9)], by decide⟩, ⟨[((0, 0, 0), qLit 1280 3), ((1, 0, 0), qLit (-512) 45)], by decide⟩, ⟨[((0, 0, 0), qLit 2048 9)], by decide⟩, ⟨[((0, 0, 0), qLit 16384 315)], by decide⟩]) ([⟨[((0, 1, 0), qLit 25 3456), ((2, 0, 0), qLit 125 864)], by decide⟩, ⟨[((0, 1, 0), qLit 5 144), ((2, 0, 0), qLit 25 36)], by decide⟩, ⟨[((0, 1, 0), qLit 1 18), ((2, 0, 0), qLit 10 9)], by decide⟩, ⟨[((0, 1, 0), qLit 4 135), ((2, 0, 0), qLit 16 27)], by decide⟩]) = [⟨[((0, 0, 0), qLit 15625 8064), ((0, 1, 0), qLit 25 3456), ((1, 0, 0), qLit (-625) 576), ((2, 0, 0), qLit 125 864)], by decide⟩, ⟨[((0, 0, 0), qLit 3125 144), ((0, 1, 0), qLit 5 144), ((1, 0, 0), qLit (-625) 72), ((2, 0, 0), qLit 25 36)], by decide⟩, ⟨[((0, 0, 0), qLit 625 6), ((0, 1, 0), qLit 1 18), ((1, 0, 0), qLit (-250) 9), ((2, 0, 0), qLit 10 9)], by decide⟩, ⟨[((0, 0, 0), qLit 2500 9), ((0, 1, 0), qLit 4 135), ((1, 0, 0), qLit (-400) 9), ((2, 0, 0), qLit 16 27)], by decide⟩, ⟨[((0, 0, 0), qLit 4000 9), ((1, 0, 0), qLit (-320) 9)], by decide⟩, ⟨[((0, 0, 0), qLit 1280 3), ((1, 0, 0), qLit (-512) 45)], by decide⟩, ⟨[((0, 0, 0), qLit 2048 9)], by decide⟩, ⟨[((0, 0, 0), qLit 16384 315)], by decide⟩] := by decide
  rw [a2]
  decide
private theorem col8_div_eq : col8DivPoly = col8_canon := by
  unfold col8DivPoly
  have t0 : fcPoly_8_lit = [QMod.one, ⟨[((0, 0, 0), qLit 481 35)], by decide⟩, ⟨[((0, 0, 0), qLit 698 9)], by decide⟩, ⟨[((0, 0, 0), qLit 10528 45)], by decide⟩, ⟨[((0, 0, 0), qLit 3680 9)], by decide⟩, ⟨[((0, 0, 0), qLit 18688 45)], by decide⟩, ⟨[((0, 0, 0), qLit 2048 9)], by decide⟩, ⟨[((0, 0, 0), qLit 16384 315)], by decide⟩] := by decide
  have t1 : PolyQMod.smulQ (RatQ.ofFrac 1 120) (PolyQMod.smulQMod Sigma1 betaPow_8_5) = [⟨[((0, 0, 0), qLit 625 576), ((1, 0, 0), qLit (-625) 576)], by decide⟩, ⟨[((0, 0, 0), qLit 625 72), ((1, 0, 0), qLit (-625) 72)], by decide⟩, ⟨[((0, 0, 0), qLit 250 9), ((1, 0, 0), qLit (-250) 9)], by decide⟩, ⟨[((0, 0, 0), qLit 400 9), ((1, 0, 0), qLit (-400) 9)], by decide⟩, ⟨[((0, 0, 0), qLit 320 9), ((1, 0, 0), qLit (-320) 9)], by decide⟩, ⟨[((0, 0, 0), qLit 512 45), ((1, 0, 0), qLit (-512) 45)], by decide⟩] := by decide
  have t2 : PolyQMod.smulQ (RatQ.ofFrac (-1) 3) (PolyQMod.smulQMod tSigma1 betaPow_8_3) = [⟨[((0, 1, 0), qLit (-125) 864), ((2, 0, 0), qLit 125 864)], by decide⟩, ⟨[((0, 1, 0), qLit (-25) 36), ((2, 0, 0), qLit 25 36)], by decide⟩, ⟨[((0, 1, 0), qLit (-10) 9), ((2, 0, 0), qLit 10 9)], by decide⟩, ⟨[((0, 1, 0), qLit (-16) 27), ((2, 0, 0), qLit 16 27)], by decide⟩] := by decide
  have t3 : PolyQMod.smulQ (RatQ.ofFrac 7 24) (PolyQMod.smulQMod Sigma3 betaPow_8_3) = [⟨[((0, 0, 0), qLit (-175) 1152), ((0, 1, 0), qLit 175 1152)], by decide⟩, ⟨[((0, 0, 0), qLit (-35) 48), ((0, 1, 0), qLit 35 48)], by decide⟩, ⟨[((0, 0, 0), qLit (-7) 6), ((0, 1, 0), qLit 7 6)], by decide⟩, ⟨[((0, 0, 0), qLit (-28) 45), ((0, 1, 0), qLit 28 45)], by decide⟩] := by decide
  have t4 : PolyQMod.smulQ (RatQ.ofFrac 4 3) (PolyQMod.smulQMod t2Sigma1 betaPow_8_1) = [⟨[((0, 0, 1), qLit (-5) 648), ((1, 1, 0), qLit 5 432), ((3, 0, 0), qLit (-5) 1296)], by decide⟩, ⟨[((0, 0, 1), qLit (-1) 81), ((1, 1, 0), qLit 1 54), ((3, 0, 0), qLit (-1) 162)], by decide⟩] := by decide
  have t5 : PolyQMod.smulQ (RatQ.ofFrac (-7) 4) (PolyQMod.smulQMod tSigma3 betaPow_8_1) = [⟨[((0, 0, 1), qLit 7 576), ((1, 1, 0), qLit (-7) 576)], by decide⟩, ⟨[((0, 0, 1), qLit 7 360), ((1, 1, 0), qLit (-7) 360)], by decide⟩] := by decide
  have t6 : PolyQMod.smulQ (RatQ.ofFrac 9 20) (PolyQMod.smulQMod Sigma5 betaPow_8_1) = [⟨[((0, 0, 0), qLit 1 224), ((0, 0, 1), qLit (-1) 224)], by decide⟩, ⟨[((0, 0, 0), qLit 1 140), ((0, 0, 1), qLit (-1) 140)], by decide⟩] := by decide
  rw [t0, t1, t2, t3, t4, t5, t6]
  have a1 : PolyQMod.add ([QMod.one, ⟨[((0, 0, 0), qLit 481 35)], by decide⟩, ⟨[((0, 0, 0), qLit 698 9)], by decide⟩, ⟨[((0, 0, 0), qLit 10528 45)], by decide⟩, ⟨[((0, 0, 0), qLit 3680 9)], by decide⟩, ⟨[((0, 0, 0), qLit 18688 45)], by decide⟩, ⟨[((0, 0, 0), qLit 2048 9)], by decide⟩, ⟨[((0, 0, 0), qLit 16384 315)], by decide⟩]) ([⟨[((0, 0, 0), qLit 625 576), ((1, 0, 0), qLit (-625) 576)], by decide⟩, ⟨[((0, 0, 0), qLit 625 72), ((1, 0, 0), qLit (-625) 72)], by decide⟩, ⟨[((0, 0, 0), qLit 250 9), ((1, 0, 0), qLit (-250) 9)], by decide⟩, ⟨[((0, 0, 0), qLit 400 9), ((1, 0, 0), qLit (-400) 9)], by decide⟩, ⟨[((0, 0, 0), qLit 320 9), ((1, 0, 0), qLit (-320) 9)], by decide⟩, ⟨[((0, 0, 0), qLit 512 45), ((1, 0, 0), qLit (-512) 45)], by decide⟩]) = [⟨[((0, 0, 0), qLit 1201 576), ((1, 0, 0), qLit (-625) 576)], by decide⟩, ⟨[((0, 0, 0), qLit 56507 2520), ((1, 0, 0), qLit (-625) 72)], by decide⟩, ⟨[((0, 0, 0), qLit 316 3), ((1, 0, 0), qLit (-250) 9)], by decide⟩, ⟨[((0, 0, 0), qLit 1392 5), ((1, 0, 0), qLit (-400) 9)], by decide⟩, ⟨[((0, 0, 0), qLit 4000 9), ((1, 0, 0), qLit (-320) 9)], by decide⟩, ⟨[((0, 0, 0), qLit 1280 3), ((1, 0, 0), qLit (-512) 45)], by decide⟩, ⟨[((0, 0, 0), qLit 2048 9)], by decide⟩, ⟨[((0, 0, 0), qLit 16384 315)], by decide⟩] := by decide
  rw [a1]
  have a2 : PolyQMod.add ([⟨[((0, 0, 0), qLit 1201 576), ((1, 0, 0), qLit (-625) 576)], by decide⟩, ⟨[((0, 0, 0), qLit 56507 2520), ((1, 0, 0), qLit (-625) 72)], by decide⟩, ⟨[((0, 0, 0), qLit 316 3), ((1, 0, 0), qLit (-250) 9)], by decide⟩, ⟨[((0, 0, 0), qLit 1392 5), ((1, 0, 0), qLit (-400) 9)], by decide⟩, ⟨[((0, 0, 0), qLit 4000 9), ((1, 0, 0), qLit (-320) 9)], by decide⟩, ⟨[((0, 0, 0), qLit 1280 3), ((1, 0, 0), qLit (-512) 45)], by decide⟩, ⟨[((0, 0, 0), qLit 2048 9)], by decide⟩, ⟨[((0, 0, 0), qLit 16384 315)], by decide⟩]) ([⟨[((0, 1, 0), qLit (-125) 864), ((2, 0, 0), qLit 125 864)], by decide⟩, ⟨[((0, 1, 0), qLit (-25) 36), ((2, 0, 0), qLit 25 36)], by decide⟩, ⟨[((0, 1, 0), qLit (-10) 9), ((2, 0, 0), qLit 10 9)], by decide⟩, ⟨[((0, 1, 0), qLit (-16) 27), ((2, 0, 0), qLit 16 27)], by decide⟩]) = [⟨[((0, 0, 0), qLit 1201 576), ((0, 1, 0), qLit (-125) 864), ((1, 0, 0), qLit (-625) 576), ((2, 0, 0), qLit 125 864)], by decide⟩, ⟨[((0, 0, 0), qLit 56507 2520), ((0, 1, 0), qLit (-25) 36), ((1, 0, 0), qLit (-625) 72), ((2, 0, 0), qLit 25 36)], by decide⟩, ⟨[((0, 0, 0), qLit 316 3), ((0, 1, 0), qLit (-10) 9), ((1, 0, 0), qLit (-250) 9), ((2, 0, 0), qLit 10 9)], by decide⟩, ⟨[((0, 0, 0), qLit 1392 5), ((0, 1, 0), qLit (-16) 27), ((1, 0, 0), qLit (-400) 9), ((2, 0, 0), qLit 16 27)], by decide⟩, ⟨[((0, 0, 0), qLit 4000 9), ((1, 0, 0), qLit (-320) 9)], by decide⟩, ⟨[((0, 0, 0), qLit 1280 3), ((1, 0, 0), qLit (-512) 45)], by decide⟩, ⟨[((0, 0, 0), qLit 2048 9)], by decide⟩, ⟨[((0, 0, 0), qLit 16384 315)], by decide⟩] := by decide
  rw [a2]
  have a3 : PolyQMod.add ([⟨[((0, 0, 0), qLit 1201 576), ((0, 1, 0), qLit (-125) 864), ((1, 0, 0), qLit (-625) 576), ((2, 0, 0), qLit 125 864)], by decide⟩, ⟨[((0, 0, 0), qLit 56507 2520), ((0, 1, 0), qLit (-25) 36), ((1, 0, 0), qLit (-625) 72), ((2, 0, 0), qLit 25 36)], by decide⟩, ⟨[((0, 0, 0), qLit 316 3), ((0, 1, 0), qLit (-10) 9), ((1, 0, 0), qLit (-250) 9), ((2, 0, 0), qLit 10 9)], by decide⟩, ⟨[((0, 0, 0), qLit 1392 5), ((0, 1, 0), qLit (-16) 27), ((1, 0, 0), qLit (-400) 9), ((2, 0, 0), qLit 16 27)], by decide⟩, ⟨[((0, 0, 0), qLit 4000 9), ((1, 0, 0), qLit (-320) 9)], by decide⟩, ⟨[((0, 0, 0), qLit 1280 3), ((1, 0, 0), qLit (-512) 45)], by decide⟩, ⟨[((0, 0, 0), qLit 2048 9)], by decide⟩, ⟨[((0, 0, 0), qLit 16384 315)], by decide⟩]) ([⟨[((0, 0, 0), qLit (-175) 1152), ((0, 1, 0), qLit 175 1152)], by decide⟩, ⟨[((0, 0, 0), qLit (-35) 48), ((0, 1, 0), qLit 35 48)], by decide⟩, ⟨[((0, 0, 0), qLit (-7) 6), ((0, 1, 0), qLit 7 6)], by decide⟩, ⟨[((0, 0, 0), qLit (-28) 45), ((0, 1, 0), qLit 28 45)], by decide⟩]) = [⟨[((0, 0, 0), qLit 2227 1152), ((0, 1, 0), qLit 25 3456), ((1, 0, 0), qLit (-625) 576), ((2, 0, 0), qLit 125 864)], by decide⟩, ⟨[((0, 0, 0), qLit 109339 5040), ((0, 1, 0), qLit 5 144), ((1, 0, 0), qLit (-625) 72), ((2, 0, 0), qLit 25 36)], by decide⟩, ⟨[((0, 0, 0), qLit 625 6), ((0, 1, 0), qLit 1 18), ((1, 0, 0), qLit (-250) 9), ((2, 0, 0), qLit 10 9)], by decide⟩, ⟨[((0, 0, 0), qLit 2500 9), ((0, 1, 0), qLit 4 135), ((1, 0, 0), qLit (-400) 9), ((2, 0, 0), qLit 16 27)], by decide⟩, ⟨[((0, 0, 0), qLit 4000 9), ((1, 0, 0), qLit (-320) 9)], by decide⟩, ⟨[((0, 0, 0), qLit 1280 3), ((1, 0, 0), qLit (-512) 45)], by decide⟩, ⟨[((0, 0, 0), qLit 2048 9)], by decide⟩, ⟨[((0, 0, 0), qLit 16384 315)], by decide⟩] := by decide
  rw [a3]
  have a4 : PolyQMod.add ([⟨[((0, 0, 0), qLit 2227 1152), ((0, 1, 0), qLit 25 3456), ((1, 0, 0), qLit (-625) 576), ((2, 0, 0), qLit 125 864)], by decide⟩, ⟨[((0, 0, 0), qLit 109339 5040), ((0, 1, 0), qLit 5 144), ((1, 0, 0), qLit (-625) 72), ((2, 0, 0), qLit 25 36)], by decide⟩, ⟨[((0, 0, 0), qLit 625 6), ((0, 1, 0), qLit 1 18), ((1, 0, 0), qLit (-250) 9), ((2, 0, 0), qLit 10 9)], by decide⟩, ⟨[((0, 0, 0), qLit 2500 9), ((0, 1, 0), qLit 4 135), ((1, 0, 0), qLit (-400) 9), ((2, 0, 0), qLit 16 27)], by decide⟩, ⟨[((0, 0, 0), qLit 4000 9), ((1, 0, 0), qLit (-320) 9)], by decide⟩, ⟨[((0, 0, 0), qLit 1280 3), ((1, 0, 0), qLit (-512) 45)], by decide⟩, ⟨[((0, 0, 0), qLit 2048 9)], by decide⟩, ⟨[((0, 0, 0), qLit 16384 315)], by decide⟩]) ([⟨[((0, 0, 1), qLit (-5) 648), ((1, 1, 0), qLit 5 432), ((3, 0, 0), qLit (-5) 1296)], by decide⟩, ⟨[((0, 0, 1), qLit (-1) 81), ((1, 1, 0), qLit 1 54), ((3, 0, 0), qLit (-1) 162)], by decide⟩]) = [⟨[((0, 0, 0), qLit 2227 1152), ((0, 0, 1), qLit (-5) 648), ((0, 1, 0), qLit 25 3456), ((1, 0, 0), qLit (-625) 576), ((1, 1, 0), qLit 5 432), ((2, 0, 0), qLit 125 864), ((3, 0, 0), qLit (-5) 1296)], by decide⟩, ⟨[((0, 0, 0), qLit 109339 5040), ((0, 0, 1), qLit (-1) 81), ((0, 1, 0), qLit 5 144), ((1, 0, 0), qLit (-625) 72), ((1, 1, 0), qLit 1 54), ((2, 0, 0), qLit 25 36), ((3, 0, 0), qLit (-1) 162)], by decide⟩, ⟨[((0, 0, 0), qLit 625 6), ((0, 1, 0), qLit 1 18), ((1, 0, 0), qLit (-250) 9), ((2, 0, 0), qLit 10 9)], by decide⟩, ⟨[((0, 0, 0), qLit 2500 9), ((0, 1, 0), qLit 4 135), ((1, 0, 0), qLit (-400) 9), ((2, 0, 0), qLit 16 27)], by decide⟩, ⟨[((0, 0, 0), qLit 4000 9), ((1, 0, 0), qLit (-320) 9)], by decide⟩, ⟨[((0, 0, 0), qLit 1280 3), ((1, 0, 0), qLit (-512) 45)], by decide⟩, ⟨[((0, 0, 0), qLit 2048 9)], by decide⟩, ⟨[((0, 0, 0), qLit 16384 315)], by decide⟩] := by decide
  rw [a4]
  have a5 : PolyQMod.add ([⟨[((0, 0, 0), qLit 2227 1152), ((0, 0, 1), qLit (-5) 648), ((0, 1, 0), qLit 25 3456), ((1, 0, 0), qLit (-625) 576), ((1, 1, 0), qLit 5 432), ((2, 0, 0), qLit 125 864), ((3, 0, 0), qLit (-5) 1296)], by decide⟩, ⟨[((0, 0, 0), qLit 109339 5040), ((0, 0, 1), qLit (-1) 81), ((0, 1, 0), qLit 5 144), ((1, 0, 0), qLit (-625) 72), ((1, 1, 0), qLit 1 54), ((2, 0, 0), qLit 25 36), ((3, 0, 0), qLit (-1) 162)], by decide⟩, ⟨[((0, 0, 0), qLit 625 6), ((0, 1, 0), qLit 1 18), ((1, 0, 0), qLit (-250) 9), ((2, 0, 0), qLit 10 9)], by decide⟩, ⟨[((0, 0, 0), qLit 2500 9), ((0, 1, 0), qLit 4 135), ((1, 0, 0), qLit (-400) 9), ((2, 0, 0), qLit 16 27)], by decide⟩, ⟨[((0, 0, 0), qLit 4000 9), ((1, 0, 0), qLit (-320) 9)], by decide⟩, ⟨[((0, 0, 0), qLit 1280 3), ((1, 0, 0), qLit (-512) 45)], by decide⟩, ⟨[((0, 0, 0), qLit 2048 9)], by decide⟩, ⟨[((0, 0, 0), qLit 16384 315)], by decide⟩]) ([⟨[((0, 0, 1), qLit 7 576), ((1, 1, 0), qLit (-7) 576)], by decide⟩, ⟨[((0, 0, 1), qLit 7 360), ((1, 1, 0), qLit (-7) 360)], by decide⟩]) = [⟨[((0, 0, 0), qLit 2227 1152), ((0, 0, 1), qLit 23 5184), ((0, 1, 0), qLit 25 3456), ((1, 0, 0), qLit (-625) 576), ((1, 1, 0), qLit (-1) 1728), ((2, 0, 0), qLit 125 864), ((3, 0, 0), qLit (-5) 1296)], by decide⟩, ⟨[((0, 0, 0), qLit 109339 5040), ((0, 0, 1), qLit 23 3240), ((0, 1, 0), qLit 5 144), ((1, 0, 0), qLit (-625) 72), ((1, 1, 0), qLit (-1) 1080), ((2, 0, 0), qLit 25 36), ((3, 0, 0), qLit (-1) 162)], by decide⟩, ⟨[((0, 0, 0), qLit 625 6), ((0, 1, 0), qLit 1 18), ((1, 0, 0), qLit (-250) 9), ((2, 0, 0), qLit 10 9)], by decide⟩, ⟨[((0, 0, 0), qLit 2500 9), ((0, 1, 0), qLit 4 135), ((1, 0, 0), qLit (-400) 9), ((2, 0, 0), qLit 16 27)], by decide⟩, ⟨[((0, 0, 0), qLit 4000 9), ((1, 0, 0), qLit (-320) 9)], by decide⟩, ⟨[((0, 0, 0), qLit 1280 3), ((1, 0, 0), qLit (-512) 45)], by decide⟩, ⟨[((0, 0, 0), qLit 2048 9)], by decide⟩, ⟨[((0, 0, 0), qLit 16384 315)], by decide⟩] := by decide
  rw [a5]
  decide

/-- **Column 8 (All `r`, Divisor-Sum Basis):**
    `F_{r, 8} = C_8^{(r+1)} + (1/120) β₈⁵ Σ₁ - (1/3) β₈³ θΣ₁ + (7/24) β₈³ Σ₃
                + (4/3) β₈ θ²Σ₁ - (7/4) β₈ θΣ₃ + (9/20) β₈ Σ₅`. -/
theorem column8_divisor_all_r (r : RatQ) :
    masterFormula r 8 =
      QMod.add
        (QMod.add
          (QMod.add
            (QMod.add
              (QMod.add
                (QMod.add
                  (QMod.smulQ (fussCatalan r 8) QMod.one)
                  (QMod.smulQ (RatQ.ofFrac 1 120 * betaK r 8 ^ 5) Sigma1))
                (QMod.smulQ (RatQ.ofFrac (-1) 3 * betaK r 8 ^ 3) tSigma1))
              (QMod.smulQ (RatQ.ofFrac 7 24 * betaK r 8 ^ 3) Sigma3))
            (QMod.smulQ (RatQ.ofFrac 4 3 * betaK r 8 ^ 1) t2Sigma1))
          (QMod.smulQ (RatQ.ofFrac (-7) 4 * betaK r 8 ^ 1) tSigma3))
        (QMod.smulQ (RatQ.ofFrac 9 20 * betaK r 8 ^ 1) Sigma5) := by
  have heis : masterFormula r 8 = PolyQMod.eval col8EisPoly r := by
    rw [column8_eisenstein_all_r r]
    unfold col8EisPoly
    rw [← betaPoly_pow_8_7, ← betaPoly_pow_8_5, ← betaPoly_pow_8_3, ← betaPoly_pow_8_1,
        PolyQMod.eval_add, PolyQMod.eval_add, PolyQMod.eval_add,
        eval_betaTerm, eval_betaTerm, eval_betaTerm, eval_betaTerm, RatQ.one_mul, RatQ.one_mul]
  have hpoly : col8EisPoly = col8DivPoly := col8_eis_eq.trans col8_div_eq.symm
  rw [heis, hpoly]
  unfold col8DivPoly
  rw [← fussCatalanPoly_8_eq, ← betaPoly_pow_8_5, ← betaPoly_pow_8_3, ← betaPoly_pow_8_1,
      PolyQMod.eval_add, PolyQMod.eval_add, PolyQMod.eval_add, PolyQMod.eval_add,
      PolyQMod.eval_add, PolyQMod.eval_add, eval_fussCatalanPoly,
      eval_betaTerm, eval_betaTerm, eval_betaTerm,
      eval_betaTerm, eval_betaTerm, eval_betaTerm]

/-! ### 5. Exact `k = 6` Burgers Quadratic Feedback & Cube Completion -/

/-- Exact `k = 6` Burgers quadratic feedback term `+3r · Σ₁²` expanded via Ramanujan closure:
    `3r · Σ₁² = (r/4) Σ₁ - (3r/2) θΣ₁ + (5r/4) Σ₃`. -/
theorem quadFeedback6_divisor (r : RatQ) :
    QMod.smulQ (RatQ.ofNat 3 * r) (QMod.mul Sigma1 Sigma1) =
      QMod.add
        (QMod.add
          (QMod.smulQ (RatQ.ofFrac 1 4 * r) Sigma1)
          (QMod.smulQ (RatQ.ofFrac (-3) 2 * r) tSigma1))
        (QMod.smulQ (RatQ.ofFrac 5 4 * r) Sigma3) := by
  rw [sigma1_sq_closure, QMod.smulQ_add, QMod.smulQ_add,
      ← QMod.mul_smulQ, ← QMod.mul_smulQ, ← QMod.mul_smulQ]
  have h1 : RatQ.ofNat 3 * r * RatQ.ofFrac 1 12 = RatQ.ofFrac 1 4 * r := by
    rw [RatQ.mul_comm (RatQ.ofNat 3) r, RatQ.mul_assoc, RatQ.mul_comm r]
    apply congrArg (· * r); decide
  have h2 : RatQ.ofNat 3 * r * RatQ.ofFrac (-1) 2 = RatQ.ofFrac (-3) 2 * r := by
    rw [RatQ.mul_comm (RatQ.ofNat 3) r, RatQ.mul_assoc, RatQ.mul_comm r]
    apply congrArg (· * r); decide
  have h3 : RatQ.ofNat 3 * r * RatQ.ofFrac 5 12 = RatQ.ofFrac 5 4 * r := by
    rw [RatQ.mul_comm (RatQ.ofNat 3) r, RatQ.mul_assoc, RatQ.mul_comm r]
    apply congrArg (· * r); decide
  rw [h1, h2, h3]

private theorem eQM_eq_masterFormula_zero_sub_one (k : Nat) :
    eQM k = QMod.sub (masterFormula 0 k) QMod.one := by
  unfold eQM
  change QMod.add (phiQM k) (QMod.neg (FPS.oneSubInvPow 1 k)) = QMod.sub (masterFormula 0 k) QMod.one
  rw [phiQM_coeff_eq_masterFormula_zero k, FPS.oneSubInvPow_one k]; rfl

private theorem eQM_4_val : eQM 4 = QMod.smulQ 3 Sigma1 := by
  rw [eQM_eq_masterFormula_zero_sub_one 4, column4_divisor_all_r 0]; decide

private theorem qmod_sub_add4_one (x1 x2 x3 : QMod) :
    QMod.sub (QMod.add (QMod.add (QMod.add (QMod.smulQ 1 QMod.one) x1) x2) x3) QMod.one =
      QMod.add (QMod.add x1 x2) x3 := by
  have h0 : QMod.add QMod.one (QMod.neg QMod.one) = QMod.zero := by decide
  rw [QMod.one_smulQ, QMod.sub, QMod.add_assoc QMod.one x1 x2,
      QMod.add_assoc QMod.one (QMod.add x1 x2) x3,
      QMod.add_comm QMod.one (QMod.add (QMod.add x1 x2) x3),
      QMod.add_assoc, h0, QMod.add_zero]

private theorem eQM_5_val :
    eQM 5 = QMod.add (QMod.add (QMod.smulQ (RatQ.ofFrac 49 8) Sigma1)
              (QMod.smulQ (RatQ.ofFrac (-5) 4) tSigma1))
              (QMod.smulQ (RatQ.ofFrac 9 8) Sigma3) := by
  rw [eQM_eq_masterFormula_zero_sub_one 5, column5_divisor_all_r 0]
  have hf : fussCatalan 0 5 = 1 := by decide
  have hb : RatQ.ofFrac 1 2 * betaK 0 5 ^ 2 = RatQ.ofFrac 49 8 := by decide
  rw [hf, hb]
  exact qmod_sub_add4_one _ _ _

private theorem eQM_6_val :
    eQM 6 = QMod.add (QMod.add (QMod.smulQ (RatQ.ofFrac 32 3) Sigma1)
              (QMod.smulQ (-6) tSigma1))
              (QMod.smulQ (RatQ.ofFrac 16 3) Sigma3) := by
  rw [eQM_eq_masterFormula_zero_sub_one 6, column6_divisor_all_r 0]
  have hf : fussCatalan 0 6 = 1 := by decide
  have hb3 : RatQ.ofFrac 1 6 * betaK 0 6 ^ 3 = RatQ.ofFrac 32 3 := by decide
  have hb1a : RatQ.ofFrac (-3) 2 * betaK 0 6 ^ 1 = -6 := by decide
  have hb1b : RatQ.ofFrac 4 3 * betaK 0 6 ^ 1 = RatQ.ofFrac 16 3 := by decide
  rw [hf, hb3, hb1a, hb1b]
  exact qmod_sub_add4_one _ _ _

/-- Exact `k = 6` linear Burgers-Lagrange contribution `[u^6]((1-u)^{-6r} E_qm)` in the divisor-sum basis:
    `(36 r³ + 72 r² + (191/4) r + 32/3) Σ₁ + (-(15/2) r - 6) θΣ₁ + ((27/4) r + 16/3) Σ₃`. -/
theorem linPart6_divisor (r : RatQ) :
    FPS.mul (FPS.oneSubInvPow (r * RatQ.ofNat 6)) eQM 6 =
      QMod.add
        (QMod.add
          (QMod.smulQ (evalRatHorner [RatQ.ofFrac 32 3, RatQ.ofFrac 191 4, 72, 36] r) Sigma1)
          (QMod.smulQ (evalRatHorner [-6, RatQ.ofFrac (-15) 2] r) tSigma1))
        (QMod.smulQ (evalRatHorner [RatQ.ofFrac 16 3, RatQ.ofFrac 27 4] r) Sigma3) := by
  unfold FPS.mul
  rw [CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_succ,
      CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_succ, CommQAlg.finSum_zero,
      CommQAlg.zero_add]
  have hz0 : eQM 0 = QMod.zero := eQM_vanishesBelow3 0 (by decide)
  have hz1 : eQM 1 = QMod.zero := eQM_vanishesBelow3 1 (by decide)
  have hz2 : eQM 2 = QMod.zero := eQM_vanishesBelow3 2 (by decide)
  rw [hz0, hz1, hz2, eQM_3_eq_Sigma1, eQM_4_val, eQM_5_val, eQM_6_val]
  change QMod.add (QMod.add (QMod.add (QMod.add (QMod.add (QMod.add
    (QMod.mul (QMod.smulQ (negBinomCoeff (r * RatQ.ofNat 6) 0) QMod.one)
      (QMod.add (QMod.add (QMod.smulQ (RatQ.ofFrac 32 3) Sigma1)
        (QMod.smulQ (-6) tSigma1))
        (QMod.smulQ (RatQ.ofFrac 16 3) Sigma3)))
    (QMod.mul (QMod.smulQ (negBinomCoeff (r * RatQ.ofNat 6) 1) QMod.one)
      (QMod.add (QMod.add (QMod.smulQ (RatQ.ofFrac 49 8) Sigma1)
        (QMod.smulQ (RatQ.ofFrac (-5) 4) tSigma1))
        (QMod.smulQ (RatQ.ofFrac 9 8) Sigma3))))
    (QMod.mul (QMod.smulQ (negBinomCoeff (r * RatQ.ofNat 6) 2) QMod.one) (QMod.smulQ 3 Sigma1)))
    (QMod.mul (QMod.smulQ (negBinomCoeff (r * RatQ.ofNat 6) 3) QMod.one) Sigma1))
    (QMod.mul (QMod.smulQ (negBinomCoeff (r * RatQ.ofNat 6) 4) QMod.one) QMod.zero))
    (QMod.mul (QMod.smulQ (negBinomCoeff (r * RatQ.ofNat 6) 5) QMod.one) QMod.zero))
    (QMod.mul (QMod.smulQ (negBinomCoeff (r * RatQ.ofNat 6) 6) QMod.one) QMod.zero) = _
  rw [QMod.mul_zero, QMod.mul_zero, QMod.mul_zero, QMod.add_zero, QMod.add_zero, QMod.add_zero]
  have ha : PolyQMod.eval (PolyQMod.smulQ (RatQ.ofNat 6) PolyQMod.varR) r =
      QMod.smulQ (r * RatQ.ofNat 6) QMod.one := by
    rw [PolyQMod.eval_smulQ, PolyQMod.eval_varR, ← QMod.mul_smulQ, RatQ.mul_comm]
  let aPoly := PolyQMod.smulQ (RatQ.ofNat 6) PolyQMod.varR
  let e5Val := QMod.add (QMod.add (QMod.smulQ (RatQ.ofFrac 49 8) Sigma1)
                 (QMod.smulQ (RatQ.ofFrac (-5) 4) tSigma1))
                 (QMod.smulQ (RatQ.ofFrac 9 8) Sigma3)
  let e6Val := QMod.add (QMod.add (QMod.smulQ (RatQ.ofFrac 32 3) Sigma1)
                 (QMod.smulQ (-6) tSigma1))
                 (QMod.smulQ (RatQ.ofFrac 16 3) Sigma3)
  let lhsPoly : PolyQMod :=
    PolyQMod.add
      (PolyQMod.add
        (PolyQMod.add
          (PolyQMod.smulQMod e6Val (negBinomPoly aPoly 0))
          (PolyQMod.smulQMod e5Val (negBinomPoly aPoly 1)))
        (PolyQMod.smulQMod (QMod.smulQ 3 Sigma1) (negBinomPoly aPoly 2)))
      (PolyQMod.smulQMod Sigma1 (negBinomPoly aPoly 3))
  let rhsPoly : PolyQMod :=
    PolyQMod.add
      (PolyQMod.add
        (PolyQMod.smulQMod Sigma1 (ofRatPoly [RatQ.ofFrac 32 3, RatQ.ofFrac 191 4, 72, 36]))
        (PolyQMod.smulQMod tSigma1 (ofRatPoly [-6, RatQ.ofFrac (-15) 2])))
      (PolyQMod.smulQMod Sigma3 (ofRatPoly [RatQ.ofFrac 16 3, RatQ.ofFrac 27 4]))
  have hpoly : lhsPoly = rhsPoly := by decide
  have heval := congrArg (fun p => PolyQMod.eval p r) hpoly
  have hlhs : PolyQMod.eval lhsPoly r =
      QMod.add (QMod.add (QMod.add
        (QMod.mul (QMod.smulQ (negBinomCoeff (r * RatQ.ofNat 6) 0) QMod.one) e6Val)
        (QMod.mul (QMod.smulQ (negBinomCoeff (r * RatQ.ofNat 6) 1) QMod.one) e5Val))
        (QMod.mul (QMod.smulQ (negBinomCoeff (r * RatQ.ofNat 6) 2) QMod.one) (QMod.smulQ 3 Sigma1)))
        (QMod.mul (QMod.smulQ (negBinomCoeff (r * RatQ.ofNat 6) 3) QMod.one) Sigma1) := by
    dsimp only [lhsPoly]
    rw [PolyQMod.eval_add, PolyQMod.eval_add, PolyQMod.eval_add,
        PolyQMod.eval_smulQMod, PolyQMod.eval_smulQMod, PolyQMod.eval_smulQMod, PolyQMod.eval_smulQMod,
        eval_negBinomPoly aPoly (r * RatQ.ofNat 6) r ha 0,
        eval_negBinomPoly aPoly (r * RatQ.ofNat 6) r ha 1,
        eval_negBinomPoly aPoly (r * RatQ.ofNat 6) r ha 2,
        eval_negBinomPoly aPoly (r * RatQ.ofNat 6) r ha 3,
        QMod.mul_comm e6Val, QMod.mul_comm e5Val,
        QMod.mul_comm (QMod.smulQ 3 Sigma1), QMod.mul_comm Sigma1]
  have hrhs : PolyQMod.eval rhsPoly r =
      QMod.add
        (QMod.add
          (QMod.smulQ (evalRatHorner [RatQ.ofFrac 32 3, RatQ.ofFrac 191 4, 72, 36] r) Sigma1)
          (QMod.smulQ (evalRatHorner [-6, RatQ.ofFrac (-15) 2] r) tSigma1))
        (QMod.smulQ (evalRatHorner [RatQ.ofFrac 16 3, RatQ.ofFrac 27 4] r) Sigma3) := by
    dsimp only [rhsPoly]
    rw [PolyQMod.eval_add, PolyQMod.eval_add,
        PolyQMod.eval_smulQMod, PolyQMod.eval_smulQMod, PolyQMod.eval_smulQMod,
        eval_ofRatPoly, eval_ofRatPoly, eval_ofRatPoly,
        QMod.smulQ_mul_right, QMod.mul_one,
        QMod.smulQ_mul_right, QMod.mul_one,
        QMod.smulQ_mul_right, QMod.mul_one]
  rw [← hlhs, heval, hrhs]

/-- **The `k = 6` Burgers Cube-Completion Theorem:**
    The linear Lagrange window `[u^6]((1-u)^{-6r} E_qm)` leaves an `r`-linear defect
    `(191/4) r` on `Σ₁` (missing `1/4` from `48`) and `-15r/2` on `θΣ₁` and `+27r/4` on `Σ₃`.
    The exact Burgers quadratic feedback `+3r · Σ₁² = (r/4) Σ₁ - (3r/2) θΣ₁ + (5r/4) Σ₃`
    closes ALL THREE channels simultaneously:
    - `Σ₁`: `191/4 + 1/4 = 48` -> exact cube `(1/6)(6r + 4)³ = (4/3)(3r + 2)³`;
    - `θΣ₁`: `-15/2 - 3/2 = -9` -> exact linear `-(3/2)(6r + 4)`;
    - `Σ₃`: `27/4 + 5/4 = 8` -> exact linear `(4/3)(6r + 4)`! -/
theorem k6_burgers_cube_completion (r : RatQ) :
    (RatQ.ofFrac 191 4 + RatQ.ofFrac 1 4 = 48) ∧
    (RatQ.ofFrac (-15) 2 + RatQ.ofFrac (-3) 2 = -9) ∧
    (RatQ.ofFrac 27 4 + RatQ.ofFrac 5 4 = 8) ∧
    (QMod.add
      (FPS.mul (FPS.oneSubInvPow (r * RatQ.ofNat 6)) eQM 6)
      (QMod.smulQ (RatQ.ofNat 3 * r) (QMod.mul Sigma1 Sigma1)) =
      QMod.add
        (QMod.add
          (QMod.smulQ (RatQ.ofFrac 1 6 * betaK r 6 ^ 3) Sigma1)
          (QMod.smulQ (RatQ.ofFrac (-3) 2 * betaK r 6 ^ 1) tSigma1))
        (QMod.smulQ (RatQ.ofFrac 4 3 * betaK r 6 ^ 1) Sigma3)) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  rw [linPart6_divisor r, quadFeedback6_divisor r]
  let lhsPoly : PolyQMod :=
    PolyQMod.add
      (PolyQMod.add
        (PolyQMod.add
          (PolyQMod.smulQMod Sigma1 (ofRatPoly [RatQ.ofFrac 32 3, RatQ.ofFrac 191 4, 72, 36]))
          (PolyQMod.smulQMod tSigma1 (ofRatPoly [-6, RatQ.ofFrac (-15) 2])))
        (PolyQMod.smulQMod Sigma3 (ofRatPoly [RatQ.ofFrac 16 3, RatQ.ofFrac 27 4])))
      (PolyQMod.add
        (PolyQMod.add
          (PolyQMod.smulQMod Sigma1 (ofRatPoly [0, RatQ.ofFrac 1 4]))
          (PolyQMod.smulQMod tSigma1 (ofRatPoly [0, RatQ.ofFrac (-3) 2])))
        (PolyQMod.smulQMod Sigma3 (ofRatPoly [0, RatQ.ofFrac 5 4])))
  let rhsPoly : PolyQMod :=
    PolyQMod.add
      (PolyQMod.add
        (PolyQMod.smulQ (RatQ.ofFrac 1 6) (PolyQMod.smulQMod Sigma1 (PolyQMod.pow (PolyQMod.betaPoly 6) 3)))
        (PolyQMod.smulQ (RatQ.ofFrac (-3) 2) (PolyQMod.smulQMod tSigma1 (PolyQMod.pow (PolyQMod.betaPoly 6) 1))))
      (PolyQMod.smulQ (RatQ.ofFrac 4 3) (PolyQMod.smulQMod Sigma3 (PolyQMod.pow (PolyQMod.betaPoly 6) 1)))
  have hpoly : lhsPoly = rhsPoly := by decide
  have heval := congrArg (fun p => PolyQMod.eval p r) hpoly
  have hlin0 (c : RatQ) : evalRatHorner [0, c] r = c * r := by
    change 0 + r * (c + r * 0) = c * r
    rw [RatQ.mul_zero, RatQ.add_zero, RatQ.zero_add, RatQ.mul_comm]
  have hlhs : PolyQMod.eval lhsPoly r =
      QMod.add
        (QMod.add
          (QMod.add
            (QMod.smulQ (evalRatHorner [RatQ.ofFrac 32 3, RatQ.ofFrac 191 4, 72, 36] r) Sigma1)
            (QMod.smulQ (evalRatHorner [-6, RatQ.ofFrac (-15) 2] r) tSigma1))
          (QMod.smulQ (evalRatHorner [RatQ.ofFrac 16 3, RatQ.ofFrac 27 4] r) Sigma3))
        (QMod.add
          (QMod.add
            (QMod.smulQ (RatQ.ofFrac 1 4 * r) Sigma1)
            (QMod.smulQ (RatQ.ofFrac (-3) 2 * r) tSigma1))
          (QMod.smulQ (RatQ.ofFrac 5 4 * r) Sigma3)) := by
    dsimp only [lhsPoly]
    rw [PolyQMod.eval_add, PolyQMod.eval_add, PolyQMod.eval_add, PolyQMod.eval_add, PolyQMod.eval_add,
        PolyQMod.eval_smulQMod, PolyQMod.eval_smulQMod, PolyQMod.eval_smulQMod,
        PolyQMod.eval_smulQMod, PolyQMod.eval_smulQMod, PolyQMod.eval_smulQMod,
        eval_ofRatPoly, eval_ofRatPoly, eval_ofRatPoly,
        eval_ofRatPoly, eval_ofRatPoly, eval_ofRatPoly,
        hlin0, hlin0, hlin0,
        QMod.smulQ_mul_right, QMod.mul_one, QMod.smulQ_mul_right, QMod.mul_one,
        QMod.smulQ_mul_right, QMod.mul_one, QMod.smulQ_mul_right, QMod.mul_one,
        QMod.smulQ_mul_right, QMod.mul_one, QMod.smulQ_mul_right, QMod.mul_one]
  have hrhs : PolyQMod.eval rhsPoly r =
      QMod.add
        (QMod.add
          (QMod.smulQ (RatQ.ofFrac 1 6 * betaK r 6 ^ 3) Sigma1)
          (QMod.smulQ (RatQ.ofFrac (-3) 2 * betaK r 6 ^ 1) tSigma1))
        (QMod.smulQ (RatQ.ofFrac 4 3 * betaK r 6 ^ 1) Sigma3) := by
    dsimp only [rhsPoly]
    rw [PolyQMod.eval_add, PolyQMod.eval_add, eval_betaTerm, eval_betaTerm, eval_betaTerm]
  rw [← hlhs, heval, hrhs]

/-! ### 6. Mystery A: Exact Structural Resolution & Root Dichotomy -/

/-- At `k = 5`, the `Σ₁` coefficient `(1/2) β₅²` equals the exact perfect square `(10r + 7)² / 8`. -/
theorem k5_sigma1_coeff_perfect_square (r : RatQ) :
    RatQ.ofFrac 1 2 * betaK r 5 ^ 2 =
      RatQ.ofFrac 1 8 * (RatQ.ofNat 10 * r + 7) ^ 2 := by
  unfold betaK
  have h5 : r * RatQ.ofNat 5 + RatQ.ofFrac ((5 + 2 : Nat) : Int) 2 =
      RatQ.ofFrac 1 2 * (RatQ.ofNat 10 * r + 7) := by
    rw [RatQ.left_distrib, ← RatQ.mul_assoc]
    have h1 : RatQ.ofFrac 1 2 * RatQ.ofNat 10 = RatQ.ofNat 5 := by decide
    have h2 : RatQ.ofFrac 1 2 * 7 = RatQ.ofFrac ((5 + 2 : Nat) : Int) 2 := by decide
    rw [h1, h2, RatQ.mul_comm r (RatQ.ofNat 5)]
  rw [h5]
  change RatQ.ofFrac 1 2 * ((RatQ.ofFrac 1 2 * (RatQ.ofNat 10 * r + 7)) *
      ((RatQ.ofFrac 1 2 * (RatQ.ofNat 10 * r + 7)) * 1)) =
    RatQ.ofFrac 1 8 * ((RatQ.ofNat 10 * r + 7) * ((RatQ.ofNat 10 * r + 7) * 1))
  rw [RatQ.mul_one, RatQ.mul_one]
  have h18 : RatQ.ofFrac 1 2 * (RatQ.ofFrac 1 2 * RatQ.ofFrac 1 2) = RatQ.ofFrac 1 8 := by decide
  rw [← h18]
  simp only [RatQ.mul_assoc, RatQ.mul_comm, RatQ.mul_left_comm]

/-- Expanded quadratic form `(1/2) β₅² = (25/2) r² + (35/2) r + 49/8` has vanishing discriminant. -/
theorem k5_sigma1_discriminant_zero :
    (RatQ.ofFrac 35 2) ^ 2 - RatQ.ofNat 4 * (RatQ.ofFrac 25 2) * (RatQ.ofFrac 49 8) = 0 := by
  decide

/-- At `k = 6`, the `Σ₁` coefficient `(1/6) β₆³` equals the exact cube `(4/3)(3r + 2)³`. -/
theorem k6_sigma1_coeff_exact_cube (r : RatQ) :
    RatQ.ofFrac 1 6 * betaK r 6 ^ 3 =
      RatQ.ofFrac 4 3 * (RatQ.ofNat 3 * r + 2) ^ 3 := by
  unfold betaK
  have h6 : r * RatQ.ofNat 6 + RatQ.ofFrac ((6 + 2 : Nat) : Int) 2 =
      RatQ.ofNat 2 * (RatQ.ofNat 3 * r + 2) := by
    rw [RatQ.left_distrib, ← RatQ.mul_assoc]
    have h1 : RatQ.ofNat 2 * RatQ.ofNat 3 = RatQ.ofNat 6 := by decide
    have h2 : RatQ.ofNat 2 * 2 = RatQ.ofFrac ((6 + 2 : Nat) : Int) 2 := by decide
    rw [h1, h2, RatQ.mul_comm r (RatQ.ofNat 6)]
  rw [h6]
  change RatQ.ofFrac 1 6 * ((RatQ.ofNat 2 * (RatQ.ofNat 3 * r + 2)) *
      ((RatQ.ofNat 2 * (RatQ.ofNat 3 * r + 2)) *
        ((RatQ.ofNat 2 * (RatQ.ofNat 3 * r + 2)) * 1))) =
    RatQ.ofFrac 4 3 * ((RatQ.ofNat 3 * r + 2) *
      ((RatQ.ofNat 3 * r + 2) * ((RatQ.ofNat 3 * r + 2) * 1)))
  rw [RatQ.mul_one, RatQ.mul_one]
  have h43 : RatQ.ofFrac 1 6 * (RatQ.ofNat 2 * (RatQ.ofNat 2 * RatQ.ofNat 2)) =
      RatQ.ofFrac 4 3 := by decide
  rw [← h43]
  simp only [RatQ.mul_assoc, RatQ.mul_comm, RatQ.mul_left_comm]

/-- **Weight-0 Contrast (Fuss-Catalan Simple Roots):**
    Unlike every positive-weight divisor-sum coefficient (which collapses to a single multiple
    root at `r = -(k+2)/(2k)` by `masterFormula_weight_slice`), the weight-0 Fuss-Catalan
    polynomial `C_k^{(r+1)}` vanishes at all `k - 1` distinct simple roots `r = -1 + s/k`
    for `s = 0, 1, ..., k - 2`! -/
private theorem fallingFact_eq_zero_of_lt (s n : Nat) (h : s < n) :
    fallingFact (RatQ.ofNat s) n = 0 := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero s h)
  | succ m ih =>
    unfold fallingFact
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with
    | inl heq =>
      subst heq
      have hsub : RatQ.ofNat s - RatQ.ofNat s = 0 := RatQ.add_neg_cancel (RatQ.ofNat s)
      rw [hsub, RatQ.mul_zero]
    | inr hlt =>
      rw [ih hlt, RatQ.zero_mul]

theorem fussCatalan_distinct_roots (k s : Nat) (hk : 0 < k) (hs : s < k - 1) :
    fussCatalan (RatQ.ofNat s * RatQ.inv (RatQ.ofNat k) - 1) k = 0 := by
  cases k with
  | zero => exact False.elim (Nat.not_lt_zero 0 hk)
  | succ m =>
    unfold fussCatalan binomQ; dsimp only
    have hmul : (RatQ.ofNat s * RatQ.inv (RatQ.ofNat (m + 1)) - 1 + 1) * RatQ.ofNat (m + 1) =
        RatQ.ofNat s := by
      have hsub : RatQ.ofNat s * RatQ.inv (RatQ.ofNat (m + 1)) - 1 + 1 =
          RatQ.ofNat s * RatQ.inv (RatQ.ofNat (m + 1)) := by
        change RatQ.ofNat s * RatQ.inv (RatQ.ofNat (m + 1)) + (-1) + 1 = _
        rw [RatQ.add_assoc, RatQ.neg_add_cancel, RatQ.add_zero]
      rw [hsub, RatQ.mul_assoc, RatQ.inv_mul_cancel _ (RatQ.ofNat_ne_zero (Nat.succ_pos m)),
          RatQ.mul_one]
    rw [hmul, fallingFact_eq_zero_of_lt s m hs, RatQ.zero_mul, RatQ.mul_zero]

/-! ### 7. Exact `k = 13` Ramanujan `Δ` Cusp-Form Onset (Both Canonical Decompositions) -/

def P10_k13 : QMod := ⟨[((0, 1, 1), qLit 203016229 44144787456000), ((1, 2, 0), qLit 968539 200658124800), ((2, 0, 1), qLit 577811 160526499840), ((3, 1, 0), qLit 542659 80263249920), ((5, 0, 0), qLit 371293 57330892800)], by decide⟩
private def theta_P10_lit : QMod := ⟨[((0, 0, 2), qLit (-203016229) 132434362368000), ((0, 3, 0), qLit (-715587977) 264868724736000), ((1, 1, 1), qLit 403 27590492160), ((2, 2, 0), qLit 17407 133772083200), ((3, 0, 1), qLit 2197 15049359360), ((4, 1, 0), qLit 28561 22932357120), ((6, 0, 0), qLit 371293 137594142720)], by decide⟩
def Q10_k13 : QMod := ⟨[((0, 1, 1), qLit 403 27590492160), ((1, 2, 0), qLit 17407 133772083200), ((2, 0, 1), qLit 2197 15049359360), ((3, 1, 0), qLit 28561 22932357120), ((5, 0, 0), qLit 371293 137594142720)], by decide⟩
def wt12_k13_canon : QMod := ⟨[((0, 0, 2), qLit 41 192148070400), ((0, 3, 0), qLit 1921 1147764473856), ((1, 1, 1), qLit 403 27590492160), ((2, 2, 0), qLit 17407 133772083200), ((3, 0, 1), qLit 2197 15049359360), ((4, 1, 0), qLit 28561 22932357120), ((6, 0, 0), qLit 371293 137594142720)], by decide⟩
private def mod12_decomp1_lit : QMod := ⟨[((0, 0, 2), qLit 239961667 156513337344000), ((0, 3, 0), qLit 846218791 313026674688000)], by decide⟩
private def mod12_decomp2_lit : QMod := ⟨[((0, 0, 2), qLit 41 192148070400), ((0, 3, 0), qLit 1921 1147764473856)], by decide⟩
private def E2_Q10_lit : QMod := ⟨[((1, 1, 1), qLit 403 27590492160), ((2, 2, 0), qLit 17407 133772083200), ((3, 0, 1), qLit 2197 15049359360), ((4, 1, 0), qLit 28561 22932357120), ((6, 0, 0), qLit 371293 137594142720)], by decide⟩

theorem isHomog_P10_k13 : QMod.isHomog 10 P10_k13 := by
  have h : P10_k13 = QMod.add (QMod.add (QMod.add (QMod.add (QMod.mono (0, 1, 1) (qLit 203016229 44144787456000)) (QMod.mono (1, 2, 0) (qLit 968539 200658124800))) (QMod.mono (2, 0, 1) (qLit 577811 160526499840))) (QMod.mono (3, 1, 0) (qLit 542659 80263249920))) (QMod.mono (5, 0, 0) (qLit 371293 57330892800)) := by decide
  rw [h]; exact QMod.isHomog_add (QMod.isHomog_add (QMod.isHomog_add (QMod.isHomog_add (QMod.isHomog_mono (0, 1, 1) (qLit 203016229 44144787456000)) (QMod.isHomog_mono (1, 2, 0) (qLit 968539 200658124800))) (QMod.isHomog_mono (2, 0, 1) (qLit 577811 160526499840))) (QMod.isHomog_mono (3, 1, 0) (qLit 542659 80263249920))) (QMod.isHomog_mono (5, 0, 0) (qLit 371293 57330892800))

theorem isHomog_Q10_k13 : QMod.isHomog 10 Q10_k13 := by
  have h : Q10_k13 = QMod.add (QMod.add (QMod.add (QMod.add (QMod.mono (0, 1, 1) (qLit 403 27590492160)) (QMod.mono (1, 2, 0) (qLit 17407 133772083200))) (QMod.mono (2, 0, 1) (qLit 2197 15049359360))) (QMod.mono (3, 1, 0) (qLit 28561 22932357120))) (QMod.mono (5, 0, 0) (qLit 371293 137594142720)) := by decide
  rw [h]; exact QMod.isHomog_add (QMod.isHomog_add (QMod.isHomog_add (QMod.isHomog_add (QMod.isHomog_mono (0, 1, 1) (qLit 403 27590492160)) (QMod.isHomog_mono (1, 2, 0) (qLit 17407 133772083200))) (QMod.isHomog_mono (2, 0, 1) (qLit 2197 15049359360))) (QMod.isHomog_mono (3, 1, 0) (qLit 28561 22932357120))) (QMod.isHomog_mono (5, 0, 0) (qLit 371293 137594142720))

private theorem theta_P10_eq : QMod.theta P10_k13 = theta_P10_lit := by
  have t0 : QMod.smulQ (qLit 203016229 44144787456000) (QMod.thetaMono (0, 1, 1)) = ⟨[((0, 0, 2), qLit (-203016229) 132434362368000), ((0, 3, 0), qLit (-203016229) 88289574912000), ((1, 1, 1), qLit 203016229 52973744947200)], by decide⟩ := by decide
  have t1 : QMod.smulQ (qLit 968539 200658124800) (QMod.thetaMono (1, 2, 0)) = ⟨[((0, 3, 0), qLit (-968539) 2407897497600), ((1, 1, 1), qLit (-968539) 300987187200), ((2, 2, 0), qLit 968539 267544166400)], by decide⟩ := by decide
  have t2 : QMod.smulQ (qLit 577811 160526499840) (QMod.thetaMono (2, 0, 1)) = ⟨[((1, 1, 1), qLit (-577811) 963158999040), ((2, 2, 0), qLit (-577811) 321052999680), ((3, 0, 1), qLit 577811 240789749760)], by decide⟩ := by decide
  have t3 : QMod.smulQ (qLit 542659 80263249920) (QMod.thetaMono (3, 1, 0)) = ⟨[((2, 2, 0), qLit (-542659) 321052999680), ((3, 0, 1), qLit (-542659) 240789749760), ((4, 1, 0), qLit 542659 137594142720)], by decide⟩ := by decide
  have t4 : QMod.smulQ (qLit 371293 57330892800) (QMod.thetaMono (5, 0, 0)) = ⟨[((4, 1, 0), qLit (-371293) 137594142720), ((6, 0, 0), qLit 371293 137594142720)], by decide⟩ := by decide
  change QMod.add (QMod.smulQ (qLit 203016229 44144787456000) (QMod.thetaMono (0, 1, 1))) (QMod.add (QMod.smulQ (qLit 968539 200658124800) (QMod.thetaMono (1, 2, 0))) (QMod.add (QMod.smulQ (qLit 577811 160526499840) (QMod.thetaMono (2, 0, 1))) (QMod.add (QMod.smulQ (qLit 542659 80263249920) (QMod.thetaMono (3, 1, 0))) (QMod.add (QMod.smulQ (qLit 371293 57330892800) (QMod.thetaMono (5, 0, 0))) (QMod.zero))))) = theta_P10_lit
  rw [QMod.add_zero, t0, t1, t2, t3, t4]
  have a3 : QMod.add (⟨[((2, 2, 0), qLit (-542659) 321052999680), ((3, 0, 1), qLit (-542659) 240789749760), ((4, 1, 0), qLit 542659 137594142720)], by decide⟩) (⟨[((4, 1, 0), qLit (-371293) 137594142720), ((6, 0, 0), qLit 371293 137594142720)], by decide⟩) = ⟨[((2, 2, 0), qLit (-542659) 321052999680), ((3, 0, 1), qLit (-542659) 240789749760), ((4, 1, 0), qLit 28561 22932357120), ((6, 0, 0), qLit 371293 137594142720)], by decide⟩ := by decide
  rw [a3]
  have a2 : QMod.add (⟨[((1, 1, 1), qLit (-577811) 963158999040), ((2, 2, 0), qLit (-577811) 321052999680), ((3, 0, 1), qLit 577811 240789749760)], by decide⟩) (⟨[((2, 2, 0), qLit (-542659) 321052999680), ((3, 0, 1), qLit (-542659) 240789749760), ((4, 1, 0), qLit 28561 22932357120), ((6, 0, 0), qLit 371293 137594142720)], by decide⟩) = ⟨[((1, 1, 1), qLit (-577811) 963158999040), ((2, 2, 0), qLit (-37349) 10701766656), ((3, 0, 1), qLit 2197 15049359360), ((4, 1, 0), qLit 28561 22932357120), ((6, 0, 0), qLit 371293 137594142720)], by decide⟩ := by decide
  rw [a2]
  have a1 : QMod.add (⟨[((0, 3, 0), qLit (-968539) 2407897497600), ((1, 1, 1), qLit (-968539) 300987187200), ((2, 2, 0), qLit 968539 267544166400)], by decide⟩) (⟨[((1, 1, 1), qLit (-577811) 963158999040), ((2, 2, 0), qLit (-37349) 10701766656), ((3, 0, 1), qLit 2197 15049359360), ((4, 1, 0), qLit 28561 22932357120), ((6, 0, 0), qLit 371293 137594142720)], by decide⟩) = ⟨[((0, 3, 0), qLit (-968539) 2407897497600), ((1, 1, 1), qLit (-18385679) 4815794995200), ((2, 2, 0), qLit 17407 133772083200), ((3, 0, 1), qLit 2197 15049359360), ((4, 1, 0), qLit 28561 22932357120), ((6, 0, 0), qLit 371293 137594142720)], by decide⟩ := by decide
  rw [a1]
  decide

private theorem mod12_decomp1_eq :
    QMod.add (QMod.smulQ (RatQ.ofFrac 231 54525952) E12)
      (QMod.smulQ (RatQ.ofFrac (-109967) 150450048000) Delta) = mod12_decomp1_lit := by
  have h1 : QMod.smulQ (RatQ.ofFrac 231 54525952) E12 = ⟨[((0, 0, 2), qLit 28875 18838716416), ((0, 3, 0), qLit 101871 37677432832)], by decide⟩ := by decide
  have h2 : QMod.smulQ (RatQ.ofFrac (-109967) 150450048000) Delta = ⟨[((0, 0, 2), qLit 109967 259977682944000), ((0, 3, 0), qLit (-109967) 259977682944000)], by decide⟩ := by decide
  rw [h1, h2]; decide

private theorem mod12_decomp2_eq :
    QMod.add (QMod.smulQ (RatQ.ofFrac 162443 86082335539200) E12)
      (QMod.smulQ (RatQ.ofFrac 32539 40120012800) Delta) = mod12_decomp2_lit := by
  have h1 : QMod.smulQ (RatQ.ofFrac 162443 86082335539200) E12 = ⟨[((0, 0, 2), qLit 812215 1189657877151744), ((0, 3, 0), qLit 1137101 944172918374400)], by decide⟩ := by decide
  have h2 : QMod.smulQ (RatQ.ofFrac 32539 40120012800) Delta = ⟨[((0, 0, 2), qLit (-32539) 69327382118400), ((0, 3, 0), qLit 32539 69327382118400)], by decide⟩ := by decide
  rw [h1, h2]; decide

private theorem E2_Q10_eq : QMod.mul QMod.E2 Q10_k13 = E2_Q10_lit := by decide

/-- For ALL `r ∈ ℚ`, the weight-12 projection of `F_{r, 13}` is `r`-invariant and equals `wt12_k13_canon`. -/
theorem k13_weight12_slice_all_r (r : RatQ) :
    QMod.weightProj 12 (masterFormula r 13) = wt12_k13_canon := by
  have h := masterFormula_weight_slice r 12 6 (by decide)
  change QMod.weightProj 12 (masterFormula r 13) =
    QMod.smulQ ((betaK r 13 ^ 0) * RatQ.inv (RatQ.ofNat (13 * fact 0))) (psiCoeff 13 6) at h
  have hpow0 : betaK r 13 ^ 0 = 1 := rfl
  rw [h, hpow0, RatQ.one_mul, psiCoeff_13_6]
  have hc : RatQ.inv (RatQ.ofNat (13 * fact 0)) = qLit 1 13 := by decide
  rw [hc]; decide

/-- **Exact `k = 13` Ramanujan `Δ` Onset — Decomposition 1 (`M̃₁₂ = ℚ E₁₂ ⊕ ℚ Δ ⊕ θ(M̃₁₀)`):**
    For ALL `r ∈ ℚ`, the weight-12 projection of `F_{r, 13}` has exact, `r`-invariant,
    strictly nonzero Ramanujan discriminant cusp-form coefficient `-109967 / 150450048000`
    (with `109967 = 11 × 13 × 769`, coprime to `150450048000`)! -/
theorem k13_ramanujan_delta_decomp1 (r : RatQ) :
    QMod.weightProj 12 (masterFormula r 13) =
      QMod.add
        (QMod.add
          (QMod.smulQ (RatQ.ofFrac 231 54525952) E12)
          (QMod.smulQ (RatQ.ofFrac (-109967) 150450048000) Delta))
        (QMod.theta P10_k13) := by
  rw [k13_weight12_slice_all_r r, mod12_decomp1_eq, theta_P10_eq]
  decide

/-- **Exact `k = 13` Ramanujan `Δ` Onset — Decomposition 2 (`M̃₁₂ = ℚ E₁₂ ⊕ ℚ Δ ⊕ E₂ M̃₁₀`):**
    Equivalently, modulo the `E₂`-ideal `E₂ M̃₁₀` (evaluating at `E₂ = 0`), the holomorphic
    modular projection has exact `r`-invariant `Δ`-coefficient `+32539 / 40120012800`
    (with `32539 = 13 × 2503`, coprime to `40120012800`)! -/
theorem k13_ramanujan_delta_decomp2 (r : RatQ) :
    QMod.weightProj 12 (masterFormula r 13) =
      QMod.add
        (QMod.add
          (QMod.smulQ (RatQ.ofFrac 162443 86082335539200) E12)
          (QMod.smulQ (RatQ.ofFrac 32539 40120012800) Delta))
        (QMod.mul QMod.E2 Q10_k13) := by
  rw [k13_weight12_slice_all_r r, mod12_decomp2_eq, E2_Q10_eq]
  decide

/-! ### 8. Direct Specializations to OEIS `A355350` (`r = 0`) and OEIS `A355360` (`r = 1`) -/

/-- **OEIS `A355350` (`r = 0`) Columns 1–6** (extending Lucas Daniel Flowers's Columns 3–5 to Column 6):
    - `F_{0,1} = 1`, `F_{0,2} = 1`, `F_{0,3} = 1 + Σ₁`, `F_{0,4} = 1 + 3 Σ₁`,
    - `F_{0,5} = 1 + (49/8) Σ₁ - (5/4) θΣ₁ + (9/8) Σ₃`,
    - `F_{0,6} = 1 + (32/3) Σ₁ - 6 θΣ₁ + (16/3) Σ₃`. -/
theorem a355350_columns_1_to_6 :
    (masterFormula 0 1 = QMod.one) ∧
    (masterFormula 0 2 = QMod.one) ∧
    (masterFormula 0 3 = QMod.add QMod.one Sigma1) ∧
    (masterFormula 0 4 = QMod.add QMod.one (QMod.smulQ 3 Sigma1)) ∧
    (masterFormula 0 5 =
      QMod.add
        (QMod.add
          (QMod.add QMod.one (QMod.smulQ (RatQ.ofFrac 49 8) Sigma1))
          (QMod.smulQ (RatQ.ofFrac (-5) 4) tSigma1))
        (QMod.smulQ (RatQ.ofFrac 9 8) Sigma3)) ∧
    (masterFormula 0 6 =
      QMod.add
        (QMod.add
          (QMod.add QMod.one (QMod.smulQ (RatQ.ofFrac 32 3) Sigma1))
          (QMod.smulQ (-6) tSigma1))
        (QMod.smulQ (RatQ.ofFrac 16 3) Sigma3)) := by
  refine ⟨column1_all_r 0, ?_, ?_, ?_, ?_, ?_⟩
  · rw [column2_divisor_all_r 0]; decide
  · rw [column3_divisor_all_r 0]; decide
  · rw [column4_divisor_all_r 0]; decide
  · rw [column5_divisor_all_r 0]
    have hf : fussCatalan 0 5 = 1 := by decide
    have hb : RatQ.ofFrac 1 2 * betaK 0 5 ^ 2 = RatQ.ofFrac 49 8 := by decide
    rw [hf, hb, QMod.one_smulQ]
  · rw [column6_divisor_all_r 0]
    have hf : fussCatalan 0 6 = 1 := by decide
    have hb3 : RatQ.ofFrac 1 6 * betaK 0 6 ^ 3 = RatQ.ofFrac 32 3 := by decide
    have hb1a : RatQ.ofFrac (-3) 2 * betaK 0 6 ^ 1 = -6 := by decide
    have hb1b : RatQ.ofFrac 4 3 * betaK 0 6 ^ 1 = RatQ.ofFrac 16 3 := by decide
    rw [hf, hb3, hb1a, hb1b, QMod.one_smulQ]

/-- **OEIS `A355360` (`r = 1`) Columns 1–6** (extending `Foundation-0/math0` Columns 1–2 to Columns 3–6):
    - `F_{1,1} = 1`, `F_{1,2} = 2`, `F_{1,3} = 5 + Σ₁`, `F_{1,4} = 14 + 7 Σ₁`,
    - `F_{1,5} = 42 + (289/8) Σ₁ - (5/4) θΣ₁ + (9/8) Σ₃`,
    - `F_{1,6} = 132 + (500/3) Σ₁ - 15 θΣ₁ + (40/3) Σ₃`. -/
theorem a355360_columns_1_to_6 :
    (masterFormula 1 1 = QMod.one) ∧
    (masterFormula 1 2 = QMod.smulQ 2 QMod.one) ∧
    (masterFormula 1 3 = QMod.add (QMod.smulQ 5 QMod.one) Sigma1) ∧
    (masterFormula 1 4 = QMod.add (QMod.smulQ 14 QMod.one) (QMod.smulQ 7 Sigma1)) ∧
    (masterFormula 1 5 =
      QMod.add
        (QMod.add
          (QMod.add (QMod.smulQ 42 QMod.one) (QMod.smulQ (RatQ.ofFrac 289 8) Sigma1))
          (QMod.smulQ (RatQ.ofFrac (-5) 4) tSigma1))
        (QMod.smulQ (RatQ.ofFrac 9 8) Sigma3)) ∧
    (masterFormula 1 6 =
      QMod.add
        (QMod.add
          (QMod.add (QMod.smulQ 132 QMod.one) (QMod.smulQ (RatQ.ofFrac 500 3) Sigma1))
          (QMod.smulQ (-15) tSigma1))
        (QMod.smulQ (RatQ.ofFrac 40 3) Sigma3)) := by
  refine ⟨column1_all_r 1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [column2_divisor_all_r 1]; decide
  · rw [column3_divisor_all_r 1]; decide
  · rw [column4_divisor_all_r 1]; decide
  · rw [column5_divisor_all_r 1]
    have hf : fussCatalan 1 5 = 42 := by decide
    have hb : RatQ.ofFrac 1 2 * betaK 1 5 ^ 2 = RatQ.ofFrac 289 8 := by decide
    rw [hf, hb]
  · rw [column6_divisor_all_r 1]
    have hf : fussCatalan 1 6 = 132 := by decide
    have hb3 : RatQ.ofFrac 1 6 * betaK 1 6 ^ 3 = RatQ.ofFrac 500 3 := by decide
    have hb1a : RatQ.ofFrac (-3) 2 * betaK 1 6 ^ 1 = -15 := by decide
    have hb1b : RatQ.ofFrac 4 3 * betaK 1 6 ^ 1 = RatQ.ofFrac 40 3 := by decide
    rw [hf, hb3, hb1a, hb1b]

end Columns
end AllRFussCatalan

