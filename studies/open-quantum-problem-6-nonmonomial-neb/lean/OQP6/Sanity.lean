import OQP6.Counterexample

/-!
# Sanity check: the definitions accept a monomial nice error basis

The Weyl–Heisenberg basis in dimension three is a nice error basis and is monomial, so neither
`IsNiceErrorBasis` nor `¬ IsMonomialBasis` is vacuous.
-/

namespace OQP6
open Lean.Grind PDStarRing

universe u

/-- The additive group `F₃²`, written multiplicatively. -/
@[reducible] def groupV3 : FinGroup (V 3) where
  mul a b := (a.1 + b.1, a.2 + b.2)
  one := (0, 0)
  inv a := (-a.1, -a.2)
  mul_assoc := by decide +kernel
  one_mul := by decide +kernel
  mul_one := by decide +kernel
  inv_mul := by decide +kernel

attribute [local instance] groupV3

variable {F : Type u} [PDStarRing F]

theorem weyl3_nice (r : Roots F) : IsNiceErrorBasis (G := V 3) (weyl r.chr3) := by
  refine ⟨⟨by decide +kernel, weyl_unitary _, fun u v => weyl_trace _ u v⟩, weyl_zero _,
    fun g h => ⟨_, r.chr3.unit _, weyl_mul _ g h⟩⟩

theorem weyl3_monomial (r : Roots F) : IsMonomialBasis (weyl r.chr3) := by
  refine ⟨Mat.one, isUnitary_one, fun u => ?_⟩
  rw [Mat.one_mul, Mat.ct_one, Mat.mul_one]
  refine ⟨⟨fun x => x - u.1, fun x => x + u.1, fun a => by grind, fun a => by grind⟩,
    fun x => r.chr3.e (u.2 * (x - u.1)), fun x => unit_ne_zero (r.chr3.unit _), fun x y => ?_⟩
  simp only [weyl]
  by_cases h : x = y + u.1
  · have h' : y = x - u.1 := by grind
    rw [ite_eq_left h, ite_eq_left h', h']
  · have h' : ¬ y = x - u.1 := fun e => h (by grind)
    rw [ite_eq_right h, ite_eq_right h']

end OQP6
