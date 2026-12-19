import Theorems.Riemann

/-!
# Hooley's hypothesis holds

Formal Conjectures states Artin's primitive root conjecture conditionally on
`HooleyHypothesis a`: the Riemann hypothesis for the Dedekind zeta function of
the splitting field of `X ^ k - a` over `ℚ`, for every squarefree `k`
(`FormalConjectures/Wikipedia/ArtinPrimitiveRootsConjecture.lean`). The upstream
proof `Theorems.extendedRiemannHypothesis` (github.com/lsernau/abc-lean at commit
6b1a33c1a32933e35fb9584b09ac00f74f4eea16) gives that hypothesis for every `a`.

The three definitions below are copied from Formal Conjectures at commit
b160bce (`FormalConjectures/Millennium/RiemannHypothesis.lean` and the Artin
file). They are placed in the namespace `PostAbc.FC` so that this file can be
imported next to a package that carries its own copies.
-/

namespace PostAbc.FC

/-- Copied from Formal Conjectures: `ERH.IsDedekindZeta`. -/
def IsDedekindZeta (K : Type*) [Field K] [NumberField K] (Z : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ Z {1}ᶜ ∧ ∀ s : ℂ, 1 < s.re → Z s = NumberField.dedekindZeta K s

/-- Copied from Formal Conjectures: `ERH.ExtendedRiemannHypothesis`. -/
def ExtendedRiemannHypothesis (K : Type*) [Field K] [NumberField K] : Prop :=
  ∀ Z : ℂ → ℂ, IsDedekindZeta K Z → ∀ s : ℂ, 0 < s.re → s.re < 1 → Z s = 0 → s.re = 1 / 2

open Polynomial in
/-- Copied from Formal Conjectures: `ArtinPrimitiveRootsConjecture.HooleyHypothesis`. -/
def HooleyHypothesis (a : ℤ) : Prop :=
  ∀ k : ℕ, Squarefree k →
    letI := NumberField.of_module_finite ℚ (X ^ k - C (a : ℚ)).SplittingField
    ExtendedRiemannHypothesis (X ^ k - C (a : ℚ)).SplittingField

/-- The extended Riemann hypothesis in Formal Conjectures' form, for every number field whose
carrier lives in the lowest universe. (The upstream theorem is stated for `K : Type`.) -/
theorem extendedRiemannHypothesis (K : Type) [Field K] [NumberField K] :
    ExtendedRiemannHypothesis K :=
  fun _ hZ _ pos lt zero => Theorems.extendedRiemannHypothesis K hZ.1 hZ.2 zero pos lt

/-- The same statement with the two structures as explicit arguments, so that they can be
read off a goal by unification. `NumberField.of_module_finite` is not an instance, and class
resolution alone does not find a number field structure on a splitting field. -/
theorem extendedRiemannHypothesis' (K : Type) (instField : Field K)
    (instNumberField : @NumberField K instField) :
    @ExtendedRiemannHypothesis K instField instNumberField :=
  @extendedRiemannHypothesis K instField instNumberField

/-- **Hooley's hypothesis holds for every integer `a`.** -/
theorem hooleyHypothesis (a : ℤ) : HooleyHypothesis a :=
  fun _ _ => extendedRiemannHypothesis' _ _ _

end PostAbc.FC

#print axioms PostAbc.FC.extendedRiemannHypothesis
#print axioms PostAbc.FC.extendedRiemannHypothesis'
#print axioms PostAbc.FC.hooleyHypothesis
