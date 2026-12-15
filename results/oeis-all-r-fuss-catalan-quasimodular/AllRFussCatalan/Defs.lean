/-
Copyright (c) 2026 Ahraz Arifuddin.
Released under Apache 2.0 license.
-/
module

@[expose] public section

/-!
# All-r Fuss–Catalan Quasimodular Master Formula and k = 13 Ramanujan Δ Onset

Pure Lean 4 (`Init` only; zero external dependencies) specification of: (1) Lagrange–Burgers
spectral-gap threshold law; (2) Ramanujan derivation on `ℚ[[E₂, E₄, E₆]]`, abstract covariant
ladder, and universal all-`k`, all-`r` Master Formula `F_{r,k}`; (3) all-`r` Columns `1..8`,
`k = 6` Burgers completion, seed gap `g = 3`, universal `Σ₁`-law, and exact Fuss–Catalan root
dichotomy; and (4) sharp `k = 13` Ramanujan `Δ` onset and direct-sum uniqueness. Scope: the
derivation laws of Theorem 2a quantify over every coefficient map in the full completion
`QPoly = ℚ[[E₂, E₄, E₆]]`, including series of unbounded weight such as `∑ₙ E₂ⁿ`; the Master
Formula columns `F_{r,k}` (and the `k = 1..8` closed forms) have bounded weight, i.e. finite
support in `ℚ[E₂, E₄, E₆]`; Theorems 1a, 1b, and the abstract ladder 2b hold over any commutative
`ℚ`-algebra satisfying the stated derivation and recurrence hypotheses. `q`-series evaluation
and Jacobi's cube identity lie outside this formalisation.
-/

namespace FussCatalanQuasimodular

/-- Operations of a commutative `ℚ`-algebra (proof-free data class). -/
class CommQAlgOps (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  smul : Rat → R → R

/-- Commutative `ℚ`-algebra axioms as a proposition. -/
class IsCommQAlg (R : Type) [CommQAlgOps R] : Prop where
  add_assoc : ∀ a b c : R, CommQAlgOps.add (CommQAlgOps.add a b) c = CommQAlgOps.add a (CommQAlgOps.add b c)
  add_comm : ∀ a b : R, CommQAlgOps.add a b = CommQAlgOps.add b a
  zero_add : ∀ a : R, CommQAlgOps.add CommQAlgOps.zero a = a
  add_neg : ∀ a : R, CommQAlgOps.add a (CommQAlgOps.neg a) = CommQAlgOps.zero
  mul_assoc : ∀ a b c : R, CommQAlgOps.mul (CommQAlgOps.mul a b) c = CommQAlgOps.mul a (CommQAlgOps.mul b c)
  mul_comm : ∀ a b : R, CommQAlgOps.mul a b = CommQAlgOps.mul b a
  one_mul : ∀ a : R, CommQAlgOps.mul CommQAlgOps.one a = a
  left_distrib : ∀ a b c : R, CommQAlgOps.mul a (CommQAlgOps.add b c) = CommQAlgOps.add (CommQAlgOps.mul a b) (CommQAlgOps.mul a c)
  one_smul : ∀ a : R, CommQAlgOps.smul 1 a = a
  zero_smul : ∀ a : R, CommQAlgOps.smul 0 a = CommQAlgOps.zero
  smul_add : ∀ q : Rat, ∀ a b : R, CommQAlgOps.smul q (CommQAlgOps.add a b) = CommQAlgOps.add (CommQAlgOps.smul q a) (CommQAlgOps.smul q b)
  add_smul : ∀ p q : Rat, ∀ a : R, CommQAlgOps.smul (p + q) a = CommQAlgOps.add (CommQAlgOps.smul p a) (CommQAlgOps.smul q a)
  mul_smul : ∀ p q : Rat, ∀ a : R, CommQAlgOps.smul (p * q) a = CommQAlgOps.smul p (CommQAlgOps.smul q a)
  smul_mul_left : ∀ q : Rat, ∀ a b : R, CommQAlgOps.mul (CommQAlgOps.smul q a) b = CommQAlgOps.smul q (CommQAlgOps.mul a b)

def CommQAlgOps.sub {R : Type} [CommQAlgOps R] (a b : R) : R := CommQAlgOps.add a (CommQAlgOps.neg b)
def CommQAlgOps.finSum {R : Type} [CommQAlgOps R] : Nat → (Nat → R) → R
  | 0, _ => CommQAlgOps.zero
  | n + 1, f => CommQAlgOps.add (CommQAlgOps.finSum n f) (f n)
def fact : Nat → Nat | 0 => 1 | n + 1 => (n + 1) * fact n
def fallingFact (x : Rat) : Nat → Rat | 0 => 1 | n + 1 => fallingFact x n * (x - (n : Rat))
def binomQ (x : Rat) (n : Nat) : Rat := fallingFact x n / ((fact n : Nat) : Rat)
def negBinomCoeff (a : Rat) : Nat → Rat | 0 => 1 | m + 1 => binomQ (a + (m : Rat)) (m + 1)
def fussCatalan (r : Rat) : Nat → Rat | 0 => 1 | k + 1 => binomQ ((r + 1) * ((k + 1 : Nat) : Rat)) k / ((k + 1 : Nat) : Rat)
def betaK (r : Rat) (k : Nat) : Rat := r * (k : Rat) + ((k + 2 : Nat) : Rat) / 2

/-- Formal power series `R[[u]]` represented by coefficient sequences `Nat → R`. -/
abbrev FPS (R : Type) := Nat → R
namespace FPS
def Eqv {R : Type} (f g : FPS R) : Prop := ∀ n : Nat, f n = g n
def VanishesBelow {R : Type} [CommQAlgOps R] (g : Nat) (f : FPS R) : Prop := ∀ n : Nat, n < g → f n = CommQAlgOps.zero
def one {R : Type} [CommQAlgOps R] : FPS R := fun n => if n = 0 then CommQAlgOps.one else CommQAlgOps.zero
def X {R : Type} [CommQAlgOps R] : FPS R := fun n => if n = 1 then CommQAlgOps.one else CommQAlgOps.zero
def add {R : Type} [CommQAlgOps R] (f g : FPS R) : FPS R := fun n => CommQAlgOps.add (f n) (g n)
def sub {R : Type} [CommQAlgOps R] (f g : FPS R) : FPS R := fun n => CommQAlgOps.sub (f n) (g n)
def smul {R : Type} [CommQAlgOps R] (q : Rat) (f : FPS R) : FPS R := fun n => CommQAlgOps.smul q (f n)
def mul {R : Type} [CommQAlgOps R] (f g : FPS R) : FPS R := fun n =>
  CommQAlgOps.finSum (n + 1) (fun i => CommQAlgOps.mul (f i) (g (n - i)))
def pow {R : Type} [CommQAlgOps R] (f : FPS R) : Nat → FPS R | 0 => one | k + 1 => mul f (pow f k)
def comp {R : Type} [CommQAlgOps R] (f g : FPS R) : FPS R := fun n =>
  CommQAlgOps.finSum (n + 1) (fun j => CommQAlgOps.mul (f j) (pow g j n))
def deriv {R : Type} [CommQAlgOps R] (f : FPS R) : FPS R := fun n => CommQAlgOps.smul ((n + 1 : Nat) : Rat) (f (n + 1))
def invUnitPrefix {R : Type} [CommQAlgOps R] (f : FPS R) : Nat → FPS R
  | 0 => fun _ => CommQAlgOps.one
  | k + 1 =>
    let prev := invUnitPrefix f k
    let next := CommQAlgOps.neg (CommQAlgOps.finSum (k + 1) (fun j => CommQAlgOps.mul (f ((k + 1) - j)) (prev j)))
    fun m => if m = k + 1 then next else prev m
def invUnit {R : Type} [CommQAlgOps R] (f : FPS R) (n : Nat) : R := invUnitPrefix f n n
def logFPS {R : Type} [CommQAlgOps R] (f : FPS R) : FPS R := fun n =>
  match n with | 0 => CommQAlgOps.zero | k + 1 => CommQAlgOps.smul (((k + 1 : Nat) : Rat)⁻¹) (mul (deriv f) (invUnit f) k)
def expFPSPrefix {R : Type} [CommQAlgOps R] (f : FPS R) : Nat → FPS R
  | 0 => fun _ => CommQAlgOps.one
  | k + 1 =>
    let prev := expFPSPrefix f k
    let next := CommQAlgOps.smul (((k + 1 : Nat) : Rat)⁻¹)
      (CommQAlgOps.finSum (k + 1) (fun i => CommQAlgOps.mul (deriv f i) (prev (k - i))))
    fun m => if m = k + 1 then next else prev m
def expFPS {R : Type} [CommQAlgOps R] (f : FPS R) (n : Nat) : R := expFPSPrefix f n n
def rpowFPS {R : Type} [CommQAlgOps R] (r : Rat) (f : FPS R) : FPS R := expFPS (smul r (logFPS f))
def oneSubInvPow {R : Type} [CommQAlgOps R] (a : Rat) : FPS R := fun n => CommQAlgOps.smul (negBinomCoeff a n) CommQAlgOps.one
end FPS

/-- Declarative specification of the Lagrange compositional flow `F(u) = Φ(u · F(u)^r)`. -/
def IsLagrangeFlow {R : Type} [CommQAlgOps R] (r : Rat) (Φ F : FPS R) : Prop :=
  F 0 = CommQAlgOps.one ∧ FPS.Eqv F (FPS.comp Φ (FPS.mul FPS.X (FPS.rpowFPS r F)))

/-- Monomial `(a, b, c)` representing `E₂^a · E₄^b · E₆^c` (weight `2a + 4b + 6c`) and `QPoly = ℚ[[E₂, E₄, E₆]]`. -/
abbrev Mon := Nat × Nat × Nat
def monWeight (m : Mon) : Nat := 2 * m.1 + 4 * m.2.1 + 6 * m.2.2
abbrev QPoly := Mon → Rat
def ratSum : Nat → (Nat → Rat) → Rat | 0, _ => 0 | n + 1, f => ratSum n f + f n

namespace QPoly
def zero : QPoly := fun _ => 0
def mono (m : Mon) (c : Rat) : QPoly := fun m' => if m' = m then c else 0
def one : QPoly := mono (0, 0, 0) 1
def E2 : QPoly := mono (1, 0, 0) 1
def E4 : QPoly := mono (0, 1, 0) 1
def E6 : QPoly := mono (0, 0, 1) 1
def add (p q : QPoly) : QPoly := fun m => p m + q m
def neg (p : QPoly) : QPoly := fun m => -(p m)
def sub (p q : QPoly) : QPoly := fun m => p m - q m
def smul (c : Rat) (p : QPoly) : QPoly := fun m => c * p m
def mul (p q : QPoly) : QPoly := fun m =>
  ratSum (m.1 + 1) (fun a => ratSum (m.2.1 + 1) (fun b => ratSum (m.2.2 + 1) (fun c =>
    p (a, b, c) * q (m.1 - a, m.2.1 - b, m.2.2 - c))))
instance : CommQAlgOps QPoly := ⟨zero, one, add, neg, mul, smul⟩
/-- Ramanujan derivation `θ = q d/dq` acting on `ℚ[[E₂, E₄, E₆]]`. -/
def theta (p : QPoly) : QPoly := fun ⟨a, b, c⟩ =>
  (if a ≥ 1 then ((((a - 1 : Nat) : Rat) / 12) + ((b : Rat) / 3) + ((c : Rat) / 2)) * p (a - 1, b, c) else 0) +
  (if b ≥ 1 then -((((a + 1 : Nat) : Rat) / 12)) * p (a + 1, b - 1, c) else 0) +
  (if c ≥ 1 then -((((b + 1 : Nat) : Rat) / 3)) * p (a, b + 1, c - 1) else 0) +
  (if b ≥ 2 then -((((c + 1 : Nat) : Rat) / 2)) * p (a, b - 2, c + 1) else 0)
def weightProj (w : Nat) (p : QPoly) : QPoly := fun m => if monWeight m = w then p m else 0
def isHomog (w : Nat) (p : QPoly) : Prop := ∀ m : Mon, p m ≠ 0 → monWeight m = w
def isWeightLe (w : Nat) (p : QPoly) : Prop := ∀ m : Mon, p m ≠ 0 → monWeight m ≤ w
end QPoly

def Sigma1 : QPoly := QPoly.smul ((1 : Rat) / 24) (QPoly.sub QPoly.one QPoly.E2)
def Sigma3 : QPoly := QPoly.smul ((1 : Rat) / 240) (QPoly.sub QPoly.E4 QPoly.one)
def Sigma5 : QPoly := QPoly.smul ((1 : Rat) / 504) (QPoly.sub QPoly.one QPoly.E6)
def tSigma1 : QPoly := QPoly.theta Sigma1
def t2Sigma1 : QPoly := QPoly.theta tSigma1
def tSigma3 : QPoly := QPoly.theta Sigma3
def E12 : QPoly := QPoly.add (QPoly.smul ((441 : Rat) / 691) (QPoly.mono (0, 3, 0) 1)) (QPoly.smul ((250 : Rat) / 691) (QPoly.mono (0, 0, 2) 1))
def Delta : QPoly := QPoly.smul ((1 : Rat) / 1728) (QPoly.sub (QPoly.mono (0, 3, 0) 1) (QPoly.mono (0, 0, 2) 1))

/-- Covariant differential ladder `c₀ = 1`, `c_{m+1} = 8 θ c_m + E₂ c_m`, seed `Φ`, and Master Formula `F_{r,k}`. -/
def cLadder : Nat → QPoly
  | 0 => QPoly.one
  | m + 1 => QPoly.add (QPoly.smul 8 (QPoly.theta (cLadder m))) (QPoly.mul QPoly.E2 (cLadder m))
def hQM : FPS QPoly := fun m => QPoly.smul (((4 ^ m * fact (2 * m + 1) : Nat) : Rat)⁻¹) (cLadder m)
def hQMEven : FPS QPoly := fun n => if n % 2 = 0 then hQM (n / 2) else QPoly.zero
def gQM0 : FPS QPoly := FPS.mul FPS.X (FPS.mul (FPS.expFPS (FPS.smul (-(1 : Rat) / 2) FPS.X)) hQMEven)
def IsPhiQM (Φ : FPS QPoly) : Prop := Φ 0 = QPoly.one ∧ FPS.Eqv (FPS.comp Φ gQM0) (FPS.expFPS FPS.X)
def psiCoeff (k j : Nat) : QPoly := FPS.pow (FPS.invUnit hQM) k j
def masterFormula (r : Rat) : Nat → QPoly
  | 0 => QPoly.one
  | m + 1 => CommQAlgOps.finSum (m / 2 + 1) (fun j =>
      let deg := m - 2 * j
      QPoly.smul (betaK r (m + 1) ^ deg / (((m + 1) * fact deg : Nat) : Rat)) (psiCoeff (m + 1) j))

end FussCatalanQuasimodular

end
