import Cancellation.Scalar
import Cancellation.M2
import Cancellation.M3
import Cancellation.Order
import Cancellation.Quadratic

namespace Cancellation

/-- A decoder is required only on the actual image of the recording map. -/
def Image {X Y : Type} (record : X → Y) := { y : Y // ∃ x, record x = y }

theorem recovery {X Y Z : Type} (record : X → Y) (observable : X → Z) :
    (∃ decode : Image record → Z, ∀ x, decode ⟨record x, x, rfl⟩ = observable x) ↔
    ∀ x y, record x = record y → observable x = observable y := by
  constructor
  · rintro ⟨decode,h⟩ x y e
    rw [← h x, ← h y]
    exact congrArg decode (Subtype.ext e)
  · intro h
    refine ⟨fun y => observable (Classical.choose y.property), ?_⟩
    intro x
    exact h _ x (Classical.choose_spec (show ∃ t, record t = record x from ⟨x,rfl⟩))

def matrixConclusion {M : Type} (m : MatrixLaws M) :=
  Bijection m.skew (fun u => m.rotation u ∧ m.offPole u) m.cayley m.cayley ∧
  ∀ u, (¬ ∃ a, m.graph u a) ↔ m.det (m.plus u) = 0

open Gaussian Simplex Quadratic

/-- Exact chart domains, recovery and the quadratic residue over the rationals.
    The full simplex with square roots is treated separately in fullChart. -/
theorem dichotomy (n : Nat) :
    Bijection (fun _ : Rat => True) circle project recover ∧
    (∀ z, (¬ ∃ w, graph z w) ↔ z = pole) ∧
    Bijection halfPlane disk C C ∧
    matrixConclusion M2.laws ∧ matrixConclusion M3.laws ∧
    Bijection (orthant (K := Rat) (n := n)) liftable square lift ∧
    (∀ p q : V n, simplex p → simplex q → ∀ t, 0 ≤ t → t ≤ 1 → simplex (mix t p q)) ∧
    (∀ p q r v : V n, Simplex.regular p → Simplex.regular q →
      transport p p v = v ∧ transport q r (transport p q v) = transport p r v) ∧
    (∀ L : Rat → Rat, ∀ p q : V n,
      potential L p - potential L q - (pair p (theta L q) - pair q (theta L q)) =
      dualValue L q - dualValue L p - (pair p (theta L q) - pair p (theta L p))) ∧
    (∀ x, Order.cone Order.generate x ↔ ∀ i, 0 ≤ Order.coordinates x i) ∧
    (∀ x b, (∀ F : Order.Dual.Test, F.f x < b) →
      Order.cone Order.generate (2*b - x.1, 2*b - x.2)) ∧
    (∀ p, Valuation.prime p → ∀ x y, Valuation.norm p (x+y) ≤
      max (Valuation.norm p x) (Valuation.norm p y)) ∧
    (∀ q : V n → Rat, law q ↔ ∃ B, Represents q B ∧ ∀ T, Represents q T → T = B) ∧
    ∀ w : V n, law (variance w) :=
  ⟨circleChart, obstruction, passive, M2.rotationChart, M3.rotationChart, squareChart,
   convex, dualFlat, fun L p q => (bregman L p q).1.symm.trans (bregman L p q).2,
   Order.oblique, Order.Dual.rel_of_forall_lt, Valuation.rationalStrongTriangle, characterize, varianceLaw⟩

end Cancellation
