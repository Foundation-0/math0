import Theorems.Riemann
import FormalConjecturesProofs.ArtinPrimitiveRootsERHFC

/-!
# Artin's primitive root conjecture, with Hooley's hypothesis discharged

The four statements below are the ones Formal Conjectures marks `research open`
in `FormalConjectures/Wikipedia/ArtinPrimitiveRootsConjecture.lean`. Each is the
composition of two proofs written by other people:

* Hooley's theorem under `HooleyHypothesis a`, from the package
  `FormalConjecturesProofs` (github.com/ChironTheCentaur/formal-conjectures-proofs
  at commit 4f4dc23aefc93e4b4aa5cd95af74f59c34de425b, Apache-2.0, Palomar entry
  PALOMAR-2026-12-09-000042);
* `Theorems.extendedRiemannHypothesis`, from github.com/lsernau/abc-lean at commit
  6b1a33c1a32933e35fb9584b09ac00f74f4eea16, which gives `HooleyHypothesis a` for
  every `a` (the same three lines as in `HooleyFromErh.lean`, repeated here on the
  package's own copies of the Formal Conjectures definitions).

`BUILD_RECEIPT.txt` records whether this file has been compiled.
-/

open scoped Topology Nat

namespace ArtinPrimitiveRootsConjecture

/-- The extended Riemann hypothesis in the package's form, with the two structures as explicit
arguments so that they can be read off a goal by unification. -/
theorem extendedRiemannHypothesis' (K : Type) (instField : Field K)
    (instNumberField : @NumberField K instField) :
    @ERH.ExtendedRiemannHypothesis K instField instNumberField :=
  fun _ hZ _ pos lt zero =>
    @Theorems.extendedRiemannHypothesis K instField instNumberField _ hZ.1 hZ.2 _ zero pos lt

/-- **Hooley's hypothesis holds for every integer `a`.** -/
theorem hooleyHypothesis (a : ℤ) : HooleyHypothesis a :=
  fun _ _ => extendedRiemannHypothesis' _ _ _

/-- **Artin's conjecture on primitive roots, first half.** -/
theorem artin_primitive_roots.parts.i (a : ℤ) (ha : ¬IsSquare a) (ha' : a ≠ -1) :
    ∃ x > 0, (S a).HasDensity x {p | p.Prime} :=
  conditional_artin_primitive_roots.parts.i a ha ha' (hooleyHypothesis a)

/-- **Artin's conjecture on primitive roots, second half.** -/
theorem artin_primitive_roots.parts.ii
    (a a_0 b : ℤ) (ha : a = a_0 * b ^ 2)
    (ha' : ∀ n m, m ≠ 1 → a ≠ n ^ m) (ha_0 : Squarefree a_0)
    (ha_0' : ¬a_0 ≡ 1 [ZMOD 4]) :
    (S a).HasDensity ArtinConstant {p | p.Prime} :=
  conditional_artin_primitive_roots.parts.ii a a_0 b ha ha' ha_0 ha_0' (hooleyHypothesis a)

/-- **Artin's conjecture on primitive roots, odd powers, `b₀ ≢ 1 (mod 4)`.** -/
theorem artin_primitive_roots.variants.part_ii_power_squarefreePart_not_modeq_one
    (a m b : ℕ) (ha : a = b ^ m) (hb : ∀ u v, 1 < u → b ≠ v ^ u) (hm₁ : 1 < m)
    (hm₂ : Odd m) (hb' : ¬ b.squarefreePart ≡ 1 [MOD 4]) :
    (S a).HasDensity (ArtinConstant * powCorrectionFactor m) {p | p.Prime} :=
  conditional_artin_primitive_roots.variants.part_ii_power_squarefreePart_not_modeq_one
    a m b ha hb hm₁ hm₂ hb' (hooleyHypothesis a)

/-- **Artin's conjecture on primitive roots, odd powers, `b₀ ≡ 1 (mod 4)`.** -/
theorem artin_primitive_roots.variants.part_ii_power_squarefreePart_modeq_one
    (a m b : ℕ) (ha : a = b ^ m) (hb : ∀ u v, 1 < u → b ≠ v ^ u) (hm₁ : 1 < m)
    (hm₂ : Odd m) (hb' : b.squarefreePart ≡ 1 [MOD 4]) :
    (S a).HasDensity
      (ArtinConstant * powCorrectionFactor m * entanglementFactor b m)
      {p | p.Prime} :=
  conditional_artin_primitive_roots.variants.part_ii_power_squarefreePart_modeq_one
    a m b ha hb hm₁ hm₂ hb' (hooleyHypothesis a)

end ArtinPrimitiveRootsConjecture

/-!
## The same four statements on definitions written out in this file

The definitions below are copied from Formal Conjectures at commit b160bce
(`FormalConjecturesForMathlib/Data/Set/Density.lean`,
`FormalConjecturesForMathlib/Data/Nat/Squarefree.lean` and
`FormalConjectures/Wikipedia/ArtinPrimitiveRootsConjecture.lean`), with `Set.` and `Nat.` dot
notation written as plain application. The four theorems after them are the statements above
restated on these copies. Lean accepts each restatement as it stands, so the package's
definitions agree with the copies up to unfolding.
-/

namespace PostAbc.FCText

open Filter
open scoped Topology

/-- Copied from Formal Conjectures: `Set.partialDensity`. -/
noncomputable abbrev partialDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) (b : β) : ℝ :=
  ((S ∩ A) ∩ Set.Iio b).ncard / (A ∩ Set.Iio b).ncard

/-- Copied from Formal Conjectures: `Set.HasDensity`. -/
def HasDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (α : ℝ) (A : Set β := Set.univ) : Prop :=
  Tendsto (fun (b : β) => partialDensity S A b) atTop (𝓝 α)

/-- Copied from Formal Conjectures: `Nat.squarefreePart`. -/
def squarefreePart (n : ℕ) : ℕ := n.factorization.prod fun (p e : ℕ) ↦ p ^ (e % 2)

/-- Copied from Formal Conjectures: `ArtinPrimitiveRootsConjecture.S`. -/
abbrev S (a : ℤ) : Set ℕ :=
  {p : ℕ | p.Prime ∧ orderOf (a : ZMod p) = (p-1 : ℕ)}

/-- Copied from Formal Conjectures: `ArtinConstant`. -/
noncomputable def ArtinConstant : ℝ :=
  ∏' p : Nat.Primes, (1 - 1 / (p * (p - 1)) : ℝ)

/-- Copied from Formal Conjectures: `powCorrectionFactor`. -/
noncomputable def powCorrectionFactor (m : ℕ) : ℝ :=
  ∏ p ∈ m.primeFactors, p * (p - 2 : ℝ) / (p ^ 2 - p - 1)

/-- Copied from Formal Conjectures: `entanglementFactor`. -/
noncomputable def entanglementFactor (b : ℕ) (m : ℕ) : ℝ :=
  (1 - (∏ p ∈ ((squarefreePart b).gcd m).primeFactors, 1 / (2 - p : ℝ)) *
    (∏ p ∈ (squarefreePart b).primeFactors \ m.primeFactors, 1 / (1 + p - p ^ 2 : ℝ)))

/-- `artin_primitive_roots.parts.i`. -/
theorem artin_parts_i (a : ℤ) (ha : ¬IsSquare a) (ha' : a ≠ -1) :
    ∃ x > 0, HasDensity (S a) x {p | p.Prime} :=
  ArtinPrimitiveRootsConjecture.artin_primitive_roots.parts.i a ha ha'

/-- `artin_primitive_roots.parts.ii`. -/
theorem artin_parts_ii
    (a a_0 b : ℤ) (ha : a = a_0 * b ^ 2)
    (ha' : ∀ n m, m ≠ 1 → a ≠ n ^ m) (ha_0 : Squarefree a_0)
    (ha_0' : ¬a_0 ≡ 1 [ZMOD 4]) :
    HasDensity (S a) ArtinConstant {p | p.Prime} :=
  ArtinPrimitiveRootsConjecture.artin_primitive_roots.parts.ii a a_0 b ha ha' ha_0 ha_0'

/-- `artin_primitive_roots.variants.part_ii_power_squarefreePart_not_modeq_one`. -/
theorem artin_power_not_modeq_one
    (a m b : ℕ) (ha : a = b ^ m) (hb : ∀ u v, 1 < u → b ≠ v ^ u) (hm₁ : 1 < m)
    (hm₂ : Odd m) (hb' : ¬ squarefreePart b ≡ 1 [MOD 4]) :
    HasDensity (S a) (ArtinConstant * powCorrectionFactor m) {p | p.Prime} :=
  ArtinPrimitiveRootsConjecture.artin_primitive_roots.variants.part_ii_power_squarefreePart_not_modeq_one
    a m b ha hb hm₁ hm₂ hb'

/-- `artin_primitive_roots.variants.part_ii_power_squarefreePart_modeq_one`. -/
theorem artin_power_modeq_one
    (a m b : ℕ) (ha : a = b ^ m) (hb : ∀ u v, 1 < u → b ≠ v ^ u) (hm₁ : 1 < m)
    (hm₂ : Odd m) (hb' : squarefreePart b ≡ 1 [MOD 4]) :
    HasDensity (S a)
      (ArtinConstant * powCorrectionFactor m * entanglementFactor b m)
      {p | p.Prime} :=
  ArtinPrimitiveRootsConjecture.artin_primitive_roots.variants.part_ii_power_squarefreePart_modeq_one
    a m b ha hb hm₁ hm₂ hb'

end PostAbc.FCText

#print axioms ArtinPrimitiveRootsConjecture.hooleyHypothesis
#print axioms ArtinPrimitiveRootsConjecture.artin_primitive_roots.parts.i
#print axioms ArtinPrimitiveRootsConjecture.artin_primitive_roots.parts.ii
#print axioms
  ArtinPrimitiveRootsConjecture.artin_primitive_roots.variants.part_ii_power_squarefreePart_not_modeq_one
#print axioms
  ArtinPrimitiveRootsConjecture.artin_primitive_roots.variants.part_ii_power_squarefreePart_modeq_one
#print axioms PostAbc.FCText.artin_parts_i
#print axioms PostAbc.FCText.artin_parts_ii
#print axioms PostAbc.FCText.artin_power_not_modeq_one
#print axioms PostAbc.FCText.artin_power_modeq_one
