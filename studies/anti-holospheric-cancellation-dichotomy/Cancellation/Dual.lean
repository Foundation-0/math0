import Cancellation.Simplex

namespace Cancellation.Simplex
open Lean.Grind

variable {K : Type} [Field K] {n : Nat}

/-- Independent coordinates of an (n+1)-outcome law. -/
def last (p : Vec K n) := 1 - total p
def regular (p : Vec K n) := (∀ i, p i ≠ 0) ∧ last p ≠ 0
def pair (p v : Vec K n) := total (fun i => p i * v i)
def H (p v : Vec K n) : Vec K n := fun i => v i / p i + total v / last p
def D (p w : Vec K n) : Vec K n := fun i => p i * (w i - pair p w)

theorem pairH (p v : Vec K n) (hp : regular p) :
    pair p (H p v) = total v / last p := by
  let c := total v / last p
  have hc : c * last p = total v := Field.div_mul_cancel hp.2
  have e : (fun i => p i * H p v i) = fun i => 1*v i + c*p i := by
    funext i
    have h : v i / p i * p i = v i := Field.div_mul_cancel (hp.1 i)
    change p i * (v i / p i + c) = _
    grind
  unfold pair
  rw [e, linear]
  change _ = c
  unfold last at hc
  grind

theorem inverseHessian (p : Vec K n) (hp : regular p) :
    (∀ v, D p (H p v) = v) ∧ (∀ w, H p (D p w) = w) := by
  constructor
  · intro v
    funext i
    unfold D
    rw [pairH p v hp]
    have h : v i / p i * p i = v i := Field.div_mul_cancel (hp.1 i)
    unfold H
    grind
  · intro w
    have e : D p w = fun i => 1*(p i*w i) + (-pair p w)*p i := by
      funext i
      unfold D
      grind
    have hm : total (D p w) = pair p w * last p := by
      rw [e, linear]
      unfold pair last
      grind
    funext i
    unfold H
    rw [hm]
    have := Field.mul_inv_cancel (hp.1 i)
    have := Field.mul_inv_cancel hp.2
    unfold D
    simp only [Field.div_eq_mul_inv]
    grind

/-- Keep the dual tangent components fixed and convert back at the endpoint. -/
def transport (p q v : Vec K n) := D q (H p v)

theorem dualFlat (p q r v : Vec K n) (hp : regular p) (hq : regular q) :
    transport p p v = v ∧ transport q r (transport p q v) = transport p r v := by
  unfold transport
  rw [(inverseHessian p hp).1, (inverseHessian q hq).2]
  exact ⟨rfl,rfl⟩

/-- For L = log these are the entropy potential, log odds, log partition
    evaluated at the log odds, and relative entropy. The algebra works
    for arbitrary supplied log values. No differentiation is assumed. -/
def potential (L : K → K) (p : Vec K n) := pair p (fun i => L (p i)) + last p * L (last p)
def theta (L : K → K) (p : Vec K n) : Vec K n := fun i => L (p i) - L (last p)
def dualValue (L : K → K) (p : Vec K n) := -L (last p)
def relative (L : K → K) (p q : Vec K n) :=
  pair p (fun i => L (p i) - L (q i)) + last p * (L (last p) - L (last q))

theorem logOddsPair (L : K → K) (p q : Vec K n) :
    pair p (theta L q) = pair p (fun i => L (q i)) - total p * L (last q) := by
  have e : (fun i => p i * theta L q i) =
      fun i => 1*(p i*L (q i)) + (-L (last q))*p i := by
    funext i
    unfold theta
    grind
  unfold pair
  rw [e, linear]
  grind

theorem legendre (L : K → K) (p : Vec K n) :
    potential L p + dualValue L p = pair p (theta L p) := by
  rw [logOddsPair]
  unfold potential dualValue last
  grind

/-- Forward Bregman divergence equals reversed dual divergence. -/
theorem bregman (L : K → K) (p q : Vec K n) :
    relative L p q = potential L p - potential L q - (pair p (theta L q) - pair q (theta L q)) ∧
    relative L p q = dualValue L q - dualValue L p - (pair p (theta L q) - pair p (theta L p)) := by
  have e : (fun i => p i * (L (p i) - L (q i))) =
      fun i => 1*(p i*L (p i)) + (-1)*(p i*L (q i)) := by
    funext i
    grind
  rw [← legendre, ← legendre, logOddsPair]
  unfold relative potential dualValue pair
  rw [e, linear]
  unfold last
  grind

/-- Differential of p = x². On Fisher tangents, the metric upstairs
    has a factor four for the unit-radius convention. -/
def tangent (x v : Vec K n) : Vec K n := fun i => 2*x i*v i

theorem pullback (x u v : Vec K n) (hx : ∀ i, x i ≠ 0) :
    total (fun i => tangent x u i * tangent x v i / square x i) = 4 * pair u v := by
  have e : (fun i => tangent x u i * tangent x v i / square x i) =
      fun i => 4*(u i*v i) + 0*u i := by
    funext i
    have nz : x i * x i ≠ 0 := fun h => (Field.of_mul_eq_zero h).elim (hx i) (hx i)
    have := Field.mul_inv_cancel nz
    unfold tangent square
    rw [Field.div_eq_mul_inv]
    grind
  rw [e,linear]
  unfold pair
  grind

theorem tangentMass (x v : Vec K n) (hv : pair x v = 0) : total (tangent x v) = 0 := by
  have e : tangent x v = fun i => 2*(x i*v i) + 0*v i := by
    funext i; unfold tangent; grind
  rw [e,linear]
  unfold pair at hv
  grind

end Cancellation.Simplex

namespace Cancellation.Simplex
open Lean.Grind Std
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K]
  [OrderedRing K] {n : Nat}

/-- Isolate the scalar supporting-line inequality needed for nonnegativity.
    For natural logs it follows from log(t) ≤ t - 1 at t = b/a. -/
theorem relativeNonnegative (L : K → K)
    (support : ∀ a b : K, 0 < a → 0 < b → a-b ≤ a*(L a - L b))
    (p q : Vec K n) (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (hr : 0 < last p) (hs : 0 < last q) : 0 ≤ relative L p q := by
  have lower : total p - total q ≤ pair p (fun i => L (p i) - L (q i)) := by
    unfold pair total sumOn
    induction List.finRange n with
    | nil => simp only [List.map_nil, List.sum_nil]; grind
    | cons i l ih =>
      simp only [List.map_cons, List.sum_cons]
      have := support _ _ (hp i) (hq i)
      grind
  have h := support _ _ hr hs
  unfold relative
  unfold last at h ⊢
  grind

end Cancellation.Simplex
