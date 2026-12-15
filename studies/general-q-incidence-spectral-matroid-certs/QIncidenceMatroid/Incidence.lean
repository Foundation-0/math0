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
# Projective Incidence Gap, Spectral Moments, and Expander Mixing

Proves the universal integer gap identity `geo q (t+1)^2 - q^t = geo q t * geo q (t+2)`,
positivity for `1 ≤ q`, constant and centered Gram eigenmodes, trace and second-moment
identities, and the finite-dimensional Expander Mixing inequality with index-bounded
(`i < n`) Gram and indicator hypotheses.
-/

namespace QIncidenceMatroid

open Cert
open Cert.Laws
open Expr (var)

def power (q : Int) : Nat → Int
  | 0 => 1
  | t + 1 => q * power q t

theorem powerNat (q t : Nat) : power q t = ↑(q ^ t) := by
  induction t with
  | zero => rw [Nat.pow_zero]; rfl
  | succ t ih => rw [power, ih, Nat.pow_succ, Nat.mul_comm]; rfl

def shift : Nat → Int → Int
  | 0, y => y
  | n + 1, y => -shift n y

theorem shiftPair (n : Nat) (y : Int) : shift (n + 2) y = shift n y :=
  negNeg (shift n y)

theorem modTwoFuel (y : Int) (fuel n : Nat) (h : n < fuel) :
    shift (Nat.modCore.go 2 (by decide) fuel n h) y = shift n y := by
  induction fuel generalizing n with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ fuel ih =>
    cases n with
    | zero => rfl
    | succ n =>
      cases n with
      | zero => rfl
      | succ n =>
        have e := Nat.div_rec_fuel_lemma (show 0 < 2 by decide) (Nat.le_add_left 2 n) h
        exact (ih ((n + 2) - 2) e).trans (shiftPair n y).symm

theorem shiftParity (n : Nat) (y : Int) : shift n y = if n % 2 = 0 then y else -y := by
  have h : shift (n % 2) y = shift n y := by
    cases n with
    | zero => rfl
    | succ n =>
      cases n with
      | zero => rfl
      | succ n =>
        change shift (Nat.modCore (n + 2) 2) y = _
        unfold Nat.modCore
        exact modTwoFuel y _ _ (Nat.lt_succ_self (n + 2))
  have b : n % 2 < 2 := by
    cases n with
    | zero => decide
    | succ n =>
      cases n with
      | zero => decide
      | succ n =>
        change Nat.modCore (n + 2) 2 < 2
        unfold Nat.modCore
        exact Nat.modCoreGo_lt (show 0 < 2 by decide) _ (Nat.lt_succ_self (n + 2))
  rw [← h]
  cases e : n % 2 with
  | zero => rfl
  | succ m =>
    rw [e] at b
    cases m with
    | zero => rfl
    | succ m => exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 2 m) b)

theorem shiftMul (x y : Int) (n : Nat) : x * shift n y = shift n (x * y) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [shift, Z.mulNeg, ih]; rfl

theorem negativePower (x : Int) (n : Nat) : power (-x) n = shift n (power x n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [power, negMul, ih, shiftMul]; rfl

theorem powerEq (q : Int) (n : Nat) : power q n = q ^ n := by
  cases q with
  | ofNat m => exact powerNat m n
  | negSucc m =>
    change power (-(↑(m + 1) : Int)) n = _
    rw [negativePower, powerNat, shiftParity]
    rfl

theorem geoOne (q : Int) : geo q 1 = 1 := by
  change 1 + q * 0 = 1
  rw [mulZero, addZero]

theorem geoStep (q : Int) (t : Nat) : geo q (t + 1) = power q t + geo q t := by
  induction t with
  | zero => rw [geoOne, geo, power, addZero]
  | succ t ih =>
    rw [geo, ih, mulAdd, ← addSwap, power, ← geo, ih]

theorem clearStep (q g : Int) :
    (q - 1) * (1 + q * g) = q * (1 + (q - 1) * g) - 1 :=
  Expr.identity (env [q, g])
    (((var 0) - 1) * (1 + (var 0) * (var 1)))
    ((var 0) * (1 + ((var 0) - 1) * (var 1)) - 1) (by decide +kernel)

theorem geoClearedPower (q : Int) (t : Nat) : (q - 1) * geo q t = power q t - 1 := by
  induction t with
  | zero => rw [geo, mulZero, power]; rfl
  | succ t ih =>
    rw [geo, clearStep, ih, power]
    change q * (1 + (power q t + -1)) - 1 = _
    rw [addSwap, Z.addComm 1, negCancel, addZero]

theorem designStep (q l : Int) :
    (1 + q * l) * (1 + q * l) = (1 + q * l - l) + l * (1 + q * (1 + q * l)) :=
  Expr.identity (env [q, l])
    ((1 + (var 0) * (var 1)) * (1 + (var 0) * (var 1)))
    ((1 + (var 0) * (var 1) - (var 1)) + (var 1) * (1 + (var 0) * (1 + (var 0) * (var 1))))
    (by decide +kernel)

theorem cancelTail (a b : Int) : a + b - b = a :=
  Expr.identity (env [a, b]) ((var 0) + (var 1) - (var 1)) (var 0) (by decide +kernel)

theorem cancelHead (a b : Int) : a + b - a = b :=
  Expr.identity (env [a, b]) ((var 0) + (var 1) - (var 0)) (var 1) (by decide +kernel)

theorem geoDiffPower (q : Int) (t : Nat) : geo q (t + 1) - geo q t = power q t := by
  rw [geoStep, cancelTail]

theorem design (q : Int) (t : Nat) :
    geo q (t + 1) * geo q (t + 1) = power q t + geo q t * geo q (t + 2) := by
  have h := geoDiffPower q t
  rw [← h]
  exact designStep q (geo q t)

theorem gap (q : Int) (t : Nat) :
    geo q (t + 1) ^ 2 - power q t = geo q t * geo q (t + 2) := by
  rw [Z.square, design, cancelHead]

theorem nnAdd {x y : Int} (a : Int.NonNeg x) (b : Int.NonNeg y) : Int.NonNeg (x + y) := by
  cases a with | mk i => cases b with | mk j => exact .mk (i + j)

theorem nnMul {x y : Int} (a : Int.NonNeg x) (b : Int.NonNeg y) : Int.NonNeg (x * y) := by
  cases a with | mk i => cases b with | mk j => exact .mk (i * j)

theorem nnSquare (x : Int) : Int.NonNeg (x * x) := by
  cases x with
  | ofNat n => exact .mk (n * n)
  | negSucc n => exact .mk ((n + 1) * (n + 1))

theorem nnCancel (n : Nat) (x : Int) (h : Int.NonNeg ((↑(n + 1) : Int) * x)) :
    Int.NonNeg x := by
  cases x with
  | ofNat i => exact .mk i
  | negSucc i =>
    change Int.NonNeg (Int.negOfNat ((n + 1) * (i + 1))) at h
    rw [Nat.mul_succ] at h
    cases h

theorem nnForm {x : Int} (h : Int.NonNeg x) : Exists (fun m : Nat => x = ↑m) := by
  cases h with | mk i => exact ⟨i, rfl⟩

theorem geoNonneg (q : Int) (h : Int.NonNeg q) (n : Nat) : Int.NonNeg (geo q n) := by
  induction n with
  | zero => exact .mk 0
  | succ n ih => exact nnAdd (.mk 1) (nnMul h ih)

theorem geoPositive (q : Int) (h : Int.NonNeg q) (n : Nat) :
    Exists (fun m : Nat => geo q (n + 1) = ↑(m + 1)) := by
  rw [geo, Z.addComm]
  cases nnForm (nnMul h (geoNonneg q h n)) with
  | intro i hi => rw [hi]; exact ⟨i, rfl⟩

theorem succOfOneLe {q : Int} (h : 1 ≤ q) : Exists (fun a : Nat => q = ↑(a + 1)) := by
  cases nnForm h with
  | intro a ha =>
    have eq1 : q = (↑a : Int) + 1 := by
      have f := congrArg (fun z => z + 1) ha
      change (q + -1) + 1 = (↑a : Int) + 1 at f
      rw [addAssoc, negCancel, addZero] at f
      exact f
    exact ⟨a, eq1⟩

theorem powerPositive {q : Int} (h : 1 ≤ q) (k : Nat) : 0 < power q k := by
  cases succOfOneLe h with
  | intro a ha =>
    rw [ha]
    have step : ∀ t : Nat, Exists (fun b : Nat => power (↑(a + 1)) t = ↑(b + 1)) := by
      intro t
      induction t with
      | zero => exact ⟨0, rfl⟩
      | succ t ih =>
        cases ih with
        | intro b hb =>
          rw [power, hb]
          change Exists (fun c : Nat => Int.ofNat ((a + 1) * (b + 1)) = Int.ofNat (c + 1))
          rw [Nat.mul_succ]
          exact ⟨(a + 1) * b + a, rfl⟩
    cases step k with
    | intro b hb =>
      rw [hb]
      change Int.NonNeg (((↑b : Int) + 1) - 1)
      rw [cancelTail]
      exact .mk b

theorem gapPositive (q : Int) (h : 1 ≤ q) (t : Nat) :
    0 < geo q (t + 2) ^ 2 - power q (t + 1) := by
  have hn : Int.NonNeg q := by
    have f := nnAdd h (.mk 1)
    change Int.NonNeg (q + -1 + 1) at f
    rw [addAssoc, negCancel, addZero] at f
    exact f
  rw [gap]
  cases geoPositive q hn t with
  | intro a ha =>
    cases geoPositive q hn (t + 2) with
    | intro b hb =>
      rw [ha, hb]
      change Int.NonNeg (Int.ofNat ((a + 1) * (b + 1)) - 1)
      rw [Nat.mul_succ]
      change Int.NonNeg ((↑((a + 1) * b + a) : Int) + 1 - 1)
      rw [cancelTail]
      exact .mk _

theorem ratioBelowOne (q : Int) (t : Nat) (h : 1 ≤ q) :
    power q (t + 1) < geo q (t + 2) ^ 2 := by
  have e := gapPositive q h t
  change Int.NonNeg ((geo q (t + 2) ^ 2 - power q (t + 1)) - 1) at e
  change Int.NonNeg (geo q (t + 2) ^ 2 + -(power q (t + 1) + 1))
  rw [Z.negSum, ← addAssoc]
  exact e

/-! Finite sums, Gram action, spectral moments, and Expander Mixing. -/

theorem sumEq (n : Nat) (f g : Vec) (h : ∀ i, i < n → f i = g i) :
    total n f = total n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total, total, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem sumConst (n : Nat) (a : Int) : total n (fun _ => a) = n * a := by
  induction n with
  | zero => exact (zeroMul _).symm
  | succ n ih =>
    rw [total, ih]
    change _ = ((n : Int) + 1) * a
    rw [addMul, oneMul]

theorem sumAdd (n : Nat) (f g : Vec) :
    total n (fun i => f i + g i) = total n f + total n g := by
  induction n with
  | zero => exact (addZero 0).symm
  | succ n ih =>
    rw [total, total, total, ih, addAssoc, addSwap (total n g), ← addAssoc, addAssoc]

theorem sumScale (n : Nat) (a : Int) (f : Vec) :
    total n (fun i => a * f i) = a * total n f := by
  induction n with
  | zero => exact (mulZero _).symm
  | succ n ih => rw [total, total, ih, mulAdd]

theorem sumNonneg (n : Nat) (f : Vec) (h : ∀ i, i < n → Int.NonNeg (f i)) :
    Int.NonNeg (total n f) := by
  induction n with
  | zero => exact .mk 0
  | succ n ih => exact nnAdd (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h n (Nat.lt_succ_self n))

theorem sumSwap (m n : Nat) (f : Matrix) :
    total m (fun i => total n (f i)) =
    total n (fun j => total m (fun i => f i j)) := by
  induction m with
  | zero => exact (sumConst n 0 |>.trans (mulZero _)).symm
  | succ m ih =>
    rw [total, ih]
    exact (sumAdd n (fun j => total m (fun i => f i j)) (f m)).symm

theorem adjoint (n : Nat) (N : Matrix) (x y : Vec) :
    dot n x (act n N y) = dot n y (act n (adj N) x) := by
  let f : Matrix := fun i j => x i * (N i j * y j)
  have h : dot n x (act n N y) = total n (fun i => total n (f i)) :=
    sumEq n _ _ (fun i _ => (sumScale n (x i) (fun j => N i j * y j)).symm)
  rw [h, sumSwap]
  apply sumEq
  intro j _
  change _ = y j * total n (fun i => N i j * x i)
  rw [← sumScale]
  apply sumEq
  intro i _
  unfold f
  rw [mulComm (N i j), mulSwap, mulComm (x i)]

theorem dotOnes (n : Nat) (x : Vec) : dot n (fun _ => 1) x = total n x :=
  sumEq n _ _ (fun i _ => oneMul (x i))

theorem mass (n : Nat) (N : Matrix) (k : Int)
    (reg : ∀ i, i < n → act n (adj N) (fun _ => 1) i = k) (y : Vec) :
    total n (act n N y) = k * total n y := by
  rw [← dotOnes, adjoint, ← sumScale]
  apply sumEq
  intro i hi
  rw [reg i hi, mulComm]

theorem constantMode (n : Nat) (d l k c : Int) (h : k * k = d + l * n) (i : Nat) :
    gram n d l (fun _ => c) i = k * k * c := by
  unfold gram
  rw [sumConst, h, addMul, mulAssoc l]

theorem centeredMode (n : Nat) (d l : Int) (x : Vec) (h : total n x = 0) (i : Nat) :
    gram n d l x i = d * x i := by
  unfold gram
  rw [h, mulZero, addZero]

theorem rayleigh (n : Nat) (d l : Int) (x : Vec) :
    dot n x (gram n d l x) = d * dot n x x + l * total n x * total n x := by
  unfold dot
  rw [← sumScale, ← sumScale, ← sumAdd]
  apply sumEq
  intro i _
  unfold gram
  rw [mulAdd, mulSwap (x i), mulComm (x i) (l * total n x)]

theorem normImage (n : Nat) (N : Matrix) (d l : Int) (h : HasGram n N d l) (y : Vec) :
    dot n (act n N y) (act n N y) = d * dot n y y + l * total n y * total n y := by
  rw [adjoint, ← rayleigh]
  exact sumEq n _ _ (fun i hi => congrArg (fun a => y i * a) (h y i hi))

theorem traceIdentity (v d l : Int) :
    v * (d + l) = (d + l * v) + (v - 1) * d :=
  Expr.identity (env [v, d, l])
    ((var 0) * ((var 1) + (var 2)))
    (((var 1) + (var 2) * (var 0)) + ((var 0) - 1) * (var 1)) (by decide +kernel)

theorem secondMoment (v d l : Int) :
    v * ((d + l) * (d + l) + (v - 1) * l * l) = (d + l * v) * (d + l * v) + (v - 1) * d * d :=
  Expr.identity (env [v, d, l])
    ((var 0) * (((var 1) + (var 2)) * ((var 1) + (var 2)) + ((var 0) - 1) * (var 2) * (var 2)))
    (((var 1) + (var 2) * (var 0)) * ((var 1) + (var 2) * (var 0)) + ((var 0) - 1) * (var 1) * (var 1))
    (by decide +kernel)

def variance (n : Nat) (x : Vec) : Int := ↑n * dot n x x - total n x * total n x
def cov (n : Nat) (x y : Vec) : Int := ↑n * dot n x y - total n x * total n y

theorem centerSquare (v a x : Int) :
    (v * x - a) * (v * x - a) = v * (v * (x * x)) + (-(v * a + v * a)) * x + a * a :=
  Expr.identity (env [v, a, x])
    (((var 0) * (var 2) - (var 1)) * ((var 0) * (var 2) - (var 1)))
    ((var 0) * ((var 0) * ((var 2) * (var 2))) +
      (-((var 0) * (var 1) + (var 0) * (var 1))) * (var 2) + (var 1) * (var 1))
    (by decide +kernel)

theorem centerSum (v a s : Int) :
    v * (v * s) + (-(v * a + v * a)) * a + v * (a * a) = v * (v * s - a * a) :=
  Expr.identity (env [v, a, s])
    ((var 0) * ((var 0) * (var 2)) +
      (-((var 0) * (var 1) + (var 0) * (var 1))) * (var 1) + (var 0) * ((var 1) * (var 1)))
    ((var 0) * ((var 0) * (var 2) - (var 1) * (var 1))) (by decide +kernel)

theorem varianceNonneg (n : Nat) (x : Vec) : Int.NonNeg (variance n x) := by
  cases n with
  | zero => exact .mk 0
  | succ m =>
    let v : Int := ↑(m + 1)
    let a := total (m + 1) x
    apply nnCancel m
    unfold variance dot
    rw [← centerSum, ← sumConst (m + 1) (a * a), ← sumScale _ (-(v * a + v * a)),
        ← sumScale _ v, ← sumScale _ v, ← sumAdd, ← sumAdd]
    apply sumNonneg
    intro i _
    rw [← centerSquare]
    exact nnSquare _

def quad (a b u w c : Int) : Int := a * a * u + b * b * w + (a * b + a * b) * c
def linear (a b : Int) (x y : Vec) : Vec := fun i => a * x i + b * y i

theorem linearSquare (a b x y : Int) :
    (a * x + b * y) * (a * x + b * y) = a * a * (x * x) + b * b * (y * y) + (a * b + a * b) * (x * y) :=
  Expr.identity (env [a, b, x, y])
    (((var 0) * (var 2) + (var 1) * (var 3)) * ((var 0) * (var 2) + (var 1) * (var 3)))
    ((var 0) * (var 0) * ((var 2) * (var 2)) + (var 1) * (var 1) * ((var 3) * (var 3)) +
      ((var 0) * (var 1) + (var 0) * (var 1)) * ((var 2) * (var 3))) (by decide +kernel)

theorem varianceExpand (a b v s t e x y : Int) :
    v * (a * a * s + b * b * t + (a * b + a * b) * e) - (a * x + b * y) * (a * x + b * y) =
    a * a * (v * s - x * x) + b * b * (v * t - y * y) + (a * b + a * b) * (v * e - x * y) :=
  Expr.identity (env [a, b, v, s, t, e, x, y])
    ((var 2) * ((var 0) * (var 0) * (var 3) + (var 1) * (var 1) * (var 4) +
      ((var 0) * (var 1) + (var 0) * (var 1)) * (var 5)) -
      ((var 0) * (var 6) + (var 1) * (var 7)) * ((var 0) * (var 6) + (var 1) * (var 7)))
    ((var 0) * (var 0) * ((var 2) * (var 3) - (var 6) * (var 6)) +
      (var 1) * (var 1) * ((var 2) * (var 4) - (var 7) * (var 7)) +
      ((var 0) * (var 1) + (var 0) * (var 1)) * ((var 2) * (var 5) - (var 6) * (var 7)))
    (by decide +kernel)

theorem psd (n : Nat) (x y : Vec) (a b : Int) :
    Int.NonNeg (quad a b (variance n x) (variance n y) (cov n x y)) := by
  have h : dot n (linear a b x y) (linear a b x y) =
      a * a * dot n x x + b * b * dot n y y + (a * b + a * b) * dot n x y := by
    unfold dot
    rw [← sumScale, ← sumScale, ← sumScale, ← sumAdd, ← sumAdd]
    exact sumEq n _ _ (fun i _ => linearSquare a b (x i) (y i))
  have e := varianceNonneg n (linear a b x y)
  unfold variance at e
  rw [h] at e
  unfold linear at e
  rw [sumAdd, sumScale, sumScale, varianceExpand] at e
  exact e

theorem firstMinor (u w c : Int) :
    (-c) * (-c) * u + u * u * w + ((-c) * u + (-c) * u) * c = u * (u * w - c * c) :=
  Expr.identity (env [u, w, c])
    ((-(var 2)) * (-(var 2)) * (var 0) + (var 0) * (var 0) * (var 1) +
      ((-(var 2)) * (var 0) + (-(var 2)) * (var 0)) * (var 2))
    ((var 0) * ((var 0) * (var 1) - (var 2) * (var 2))) (by decide +kernel)

theorem otherMinor (u w c : Int) :
    w * w * u + (-c) * (-c) * w + (w * (-c) + w * (-c)) * c = w * (u * w - c * c) :=
  Expr.identity (env [u, w, c])
    ((var 1) * (var 1) * (var 0) + (-(var 2)) * (-(var 2)) * (var 1) +
      ((var 1) * (-(var 2)) + (var 1) * (-(var 2))) * (var 2))
    ((var 1) * ((var 0) * (var 1) - (var 2) * (var 2))) (by decide +kernel)

theorem nullMinor (c : Int) :
    1 * 1 * 0 + (-c) * (-c) * 0 + (1 * (-c) + 1 * (-c)) * c = (1 + 1) * (0 * 0 - c * c) :=
  Expr.identity (env [c])
    (1 * 1 * 0 + (-(var 0)) * (-(var 0)) * 0 + (1 * (-(var 0)) + 1 * (-(var 0))) * (var 0))
    ((1 + 1) * (0 * 0 - (var 0) * (var 0))) (by decide +kernel)

theorem discriminant (u w c : Int) (hu : Int.NonNeg u) (hw : Int.NonNeg w)
    (h : ∀ a b, Int.NonNeg (quad a b u w c)) : c * c ≤ u * w := by
  cases hu with
  | mk i =>
    cases i with
    | succ i =>
      have e := h (-c) (Int.ofNat (i + 1))
      unfold quad at e
      rw [firstMinor] at e
      exact nnCancel i _ e
    | zero =>
      cases hw with
      | mk j =>
        cases j with
        | succ j =>
          have e := h (Int.ofNat (j + 1)) (-c)
          unfold quad at e
          rw [otherMinor] at e
          exact nnCancel j _ e
        | zero =>
          have e := h 1 (-c)
          change Int.NonNeg (1 * 1 * 0 + (-c) * (-c) * 0 + (1 * (-c) + 1 * (-c)) * c) at e
          rw [nullMinor] at e
          exact nnCancel 1 _ e

theorem covarianceBound (n : Nat) (x y : Vec) :
    cov n x y * cov n x y ≤ variance n x * variance n y :=
  discriminant _ _ _ (varianceNonneg n x) (varianceNonneg n y) (psd n x y)

theorem indicatorNorm (n : Nat) (x : Vec) (h : Indicator n x) : dot n x x = total n x := by
  apply sumEq
  intro i hi
  cases h i hi with
  | inl e => rw [e]; rfl
  | inr e => rw [e]; rfl

theorem imageVariance (v d l k y : Int) :
    v * (d * y + l * y * y) - k * y * (k * y) = d * (v * y - y * y) + (d + l * v - k * k) * y * y :=
  Expr.identity (env [v, d, l, k, y])
    ((var 0) * ((var 1) * (var 4) + (var 2) * (var 4) * (var 4)) -
      (var 3) * (var 4) * ((var 3) * (var 4)))
    ((var 1) * ((var 0) * (var 4) - (var 4) * (var 4)) +
      ((var 1) + (var 2) * (var 0) - (var 3) * (var 3)) * (var 4) * (var 4))
    (by decide +kernel)

theorem discrepancy (v k x y e : Int) :
    v * e - x * (k * y) = v * e - k * x * y :=
  Expr.identity (env [v, k, x, y, e])
    ((var 0) * (var 4) - (var 2) * ((var 1) * (var 3)))
    ((var 0) * (var 4) - (var 1) * (var 2) * (var 3)) (by decide +kernel)

theorem minusSelf (a : Int) : a - a = 0 := (Z.addComm a (-a)).trans (negCancel a)

theorem mixing (n : Nat) (N : Matrix) (d l k : Int)
    (h : HasGram n N d l) (reg : ∀ i, i < n → act n (adj N) (fun _ => 1) i = k)
    (balance : k * k = d + l * n) (x y : Vec) (hx : Indicator n x) (hy : Indicator n y) :
    (↑n * dot n x (act n N y) - k * total n x * total n y) ^ 2 ≤
    (↑n * total n x - total n x * total n x) * (d * (↑n * total n y - total n y * total n y)) := by
  have e := covarianceBound n x (act n N y)
  unfold cov variance at e
  rw [mass n N k reg, normImage n N d l h, indicatorNorm n x hx, indicatorNorm n y hy,
      imageVariance, balance, minusSelf, zeroMul, zeroMul, addZero, discrepancy] at e
  rw [Z.square]
  exact e

end QIncidenceMatroid
