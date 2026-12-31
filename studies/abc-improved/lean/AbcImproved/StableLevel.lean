import New.Vojta.AuxiliaryPolynomial.Level
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.RingTheory.WittVector.Identities

/-!
# AbcImproved.StableLevel: why the auxiliary degree grows like `log m`

The constant of the `abc` inequality is a double tower because the auxiliary polynomial of
`Abc.exists_isAuxiliary_two_pow` has differential degree `D` proportional to `l = log₂ m`, where
`m + 1` is the length of the Witt vectors. This file isolates the reason in the count and shows
that no change of the *level* removes it.

The count of `New.Vojta.AuxiliaryPolynomial` weighs a monomial in the Witt coordinates by
`exp (-β · level)`, where the coordinate `j` has the weight `p ^ j` and the level `j p ^ j`. It may
do so because substitutions do not raise the level (`WittVector.IsIsobaricWithPole.mul`). Under
this Gibbs law the exponent of the coordinate `j` is geometric with ratio `exp (-β j p ^ j)`, so
the coordinate contributes the mean weight `p ^ j / (exp (β j p ^ j) - 1) ≤ 1 / (β j)`, and the
weight of the coordinates `1, …, m` has mean at most `(1 + log m) / β`: a harmonic sum
(`Gibbs.lean` cites Rényi for it). The degree `D` that the count can afford is this mean, in units
of `p ^ m`.

Here a level is any function `lvl : ℕ → ℕ` on the coordinates, and it is *stable* if products of
Witt vectors over `𝔽_p[T]` keep the bounds `deg x_j ≤ lvl j`.

* `IsStable.superadditive`: a stable level has `p ^ j · lvl i + p ^ i · lvl j ≤ lvl (i + j)`.
  The reason is the identity `V ^ i [a] · V ^ j [b] = V ^ (i + j) [a ^ p ^ j b ^ p ^ i]` in
  characteristic `p` (`WittVector.iterate_verschiebung_mul_coeff`).
* `IsStable.levelWeight_le`: hence a stable level with `p ≤ lvl 1` has `j p ^ j ≤ lvl j`.
* `isStable_levelWeight`: the level `j p ^ j` of the source is stable. So it is the least stable
  level with `p ≤ lvl 1`.
* `IsStable.gibbsMeanWeight_le`: for every stable level with `p ≤ lvl 1` the Gibbs mean of the
  weight of the coordinates `1, …, m` is at most `(1 + log m) / β`.

The hypothesis `p ≤ lvl 1` is the case `j = 1` of "the level is at least the weight in the
coordinates `1, …, m`". The source uses that property to make pole conditions cheap: a monomial
whose weight in `u₁, …, u_m` is at least `g` then has the factor `exp (-β g)`
(`JetCount.tailBound`).

## What this does and does not show

It shows that the logarithm is not an artefact of the choice `j p ^ j`: among levels that are kept
by multiplication and dominate the weight of the first coordinate, that choice is pointwise least,
and every other one gives a smaller mean. It does not bound the true rank of the linear system,
which the count only estimates, and it says nothing about a level with `lvl 1 = 0`. For vectors of
length `m + 1` the level `p ^ j` on the coordinates `j > m / 2` and `0` below is such a level:
`scripts/verify_stable_level.py` checks in exact arithmetic that sums and products keep it for
`(p, m) = (2, 4), (3, 3), (5, 2)`; this file does not prove it. With such a level the Gibbs factor
no longer pays for pole conditions in the low coordinates, and those would have to be counted in
another way. The same script checks, for those `(p, m)` and all levels `κ_j p ^ j` with
`κ_j ≤ 4`, that the levels kept by sums and products are exactly the nondecreasing ones with
`κ_i + κ_j ≤ κ_(i + j)`.
-/

open Polynomial WittVector Finset

noncomputable section

namespace Abc.StableLevel

variable {p : ℕ} [hp : Fact p.Prime] {lvl : ℕ → ℕ}

/-- A level `lvl` bounds the degree of each Witt coordinate. It is *stable* if products of Witt
vectors over `𝔽_p[T]` keep these bounds: when the coordinate `j` of `x` and of `y` has degree at
most `lvl j` for every `j`, so has the coordinate `j` of `x * y`. -/
def IsStable (p : ℕ) [Fact p.Prime] (lvl : ℕ → ℕ) : Prop :=
  ∀ x y : WittVector p (ZMod p)[X],
    (∀ j, (x.coeff j).natDegree ≤ lvl j) → (∀ j, (y.coeff j).natDegree ≤ lvl j) →
      ∀ j, ((x * y).coeff j).natDegree ≤ lvl j

/-- The vector `V ^ i [T ^ a]` has `T ^ a` in the coordinate `i` and zero elsewhere, so it obeys
every level with `a ≤ lvl i`. -/
theorem natDegree_coeff_verschiebung_teichmuller_le (i a j : ℕ) (h : a ≤ lvl i) :
    ((verschiebung^[i] (teichmuller p ((X : (ZMod p)[X]) ^ a))).coeff j).natDegree ≤ lvl j := by
  rcases lt_trichotomy j i with hlt | rfl | hgt
  · simp [iterate_verschiebung_coeff_eq_zero _ hlt]
  · have coeff := iterate_verschiebung_coeff (teichmuller p ((X : (ZMod p)[X]) ^ a)) j 0
    rw [zero_add] at coeff
    rwa [coeff, teichmuller_coeff_zero, natDegree_X_pow]
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 + i := ⟨j - i - 1, by omega⟩
    rw [iterate_verschiebung_coeff, teichmuller_coeff_pos _ _ _ k.succ_pos]
    simp

/-- **Stable levels are superadditive.** As `V ^ i [a] · V ^ j [b]` has the coordinate
`a ^ p ^ j b ^ p ^ i` at `i + j`, a level kept by products has
`p ^ j lvl i + p ^ i lvl j ≤ lvl (i + j)`. For `i = j = 1` this is the term `x₁ ^ p y₁ ^ p` of
`(x y)₂` in the comments of `New.Vojta.AuxiliaryPolynomial.Level`. -/
theorem IsStable.superadditive (h : IsStable p lvl) (i j : ℕ) :
    p ^ j * lvl i + p ^ i * lvl j ≤ lvl (i + j) := by
  have key := h _ _ (fun k ↦ natDegree_coeff_verschiebung_teichmuller_le i (lvl i) k le_rfl)
    (fun k ↦ natDegree_coeff_verschiebung_teichmuller_le j (lvl j) k le_rfl) (i + j)
  rw [iterate_verschiebung_mul_coeff, teichmuller_coeff_zero, teichmuller_coeff_zero, ← pow_mul,
    ← pow_mul, ← pow_add, natDegree_X_pow] at key
  linarith [mul_comm (lvl i) (p ^ j), mul_comm (lvl j) (p ^ i)]

/-- The weight in the coordinates `1, …, m` is not a stable level: the term `x₁ ^ p y₁ ^ p` of
`(x y)₂` has twice the weight of the coordinate `2`. So a stable level cannot charge every higher
coordinate the same price per unit of weight. -/
theorem not_isStable_higherWeight : ¬ IsStable p fun j ↦ if j = 0 then 0 else p ^ j := by
  intro h
  have two := h.superadditive 1 1
  have pos : 0 < p * p := Nat.mul_pos hp.out.pos hp.out.pos
  simp only [one_ne_zero, ite_false, show (1 + 1 : ℕ) ≠ 0 by norm_num, pow_one,
    show p ^ (1 + 1) = p * p by ring] at two
  omega

/-- A stable level grows at least linearly in the index, against the weight `p ^ j`. -/
theorem IsStable.mul_pow_mul_le (h : IsStable p lvl) (j : ℕ) :
    j * p ^ j * lvl 1 ≤ p * lvl j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have step := h.superadditive j 1
    calc (j + 1) * p ^ (j + 1) * lvl 1
      _ = p * (j * p ^ j * lvl 1) + p * (p ^ j * lvl 1) := by ring
      _ ≤ p * (p * lvl j) + p * (p ^ j * lvl 1) := by gcongr
      _ = p * (p ^ 1 * lvl j + p ^ j * lvl 1) := by ring
      _ ≤ p * lvl (j + 1) := by gcongr

/-- **The level of the source is the least one.** A stable level with `p ≤ lvl 1` is at least
`j p ^ j` at every coordinate `j`. -/
theorem IsStable.levelWeight_le (h : IsStable p lvl) (h1 : p ≤ lvl 1) (j : ℕ) :
    j * p ^ j ≤ lvl j := by
  refine Nat.le_of_mul_le_mul_left ?_ hp.out.pos
  calc p * (j * p ^ j)
    _ = j * p ^ j * p := by ring
    _ ≤ j * p ^ j * lvl 1 := by gcongr
    _ ≤ p * lvl j := h.mul_pow_mul_le j

/-- **The level `j p ^ j` is stable**: the case `c = 0`, `t = 1` of
`WittVector.IsIsobaricWithPole.mul` for the filtration of `𝔽_p[T]` by degree. -/
theorem isStable_levelWeight : IsStable p fun j ↦ j * p ^ j := by
  intro x y hx hy j
  let 𝒜 : ℕ → Submodule (ZMod p) (ZMod p)[X] := fun d ↦ degreeLE (ZMod p) d
  have mono : Monotone 𝒜 := fun a b hab ↦ degreeLE_mono (mod_cast hab)
  have : SetLike.GradedMonoid 𝒜 :=
    { one_mem := by simp [𝒜, mem_degreeLE]
      mul_mem := fun a b f g hf hg ↦ by
        simp only [𝒜, mem_degreeLE] at hf hg ⊢
        exact (degree_mul_le f g).trans (by push_cast; exact add_le_add hf hg) }
  have isobaric (z : WittVector p (ZMod p)[X]) (hz : ∀ k, (z.coeff k).natDegree ≤ k * p ^ k) :
      z.IsIsobaricWithPole 𝒜 (j + 1) 0 1 := fun k _ ↦ by
    simp only [𝒜, mem_degreeLE, smul_eq_mul, zero_add, mul_one]
    exact natDegree_le_iff_degree_le.1 (by simpa [mul_comm] using hz k)
  have mem := IsIsobaricWithPole.mul mono zero_le_one (isobaric x hx) (isobaric y hy) j
    j.lt_succ_self
  simp only [𝒜, mem_degreeLE, smul_eq_mul, zero_add, mul_one] at mem
  simpa [mul_comm] using natDegree_le_iff_degree_le.2 mem

/-- The mean weight of the coordinates `1, …, m` under the Gibbs law of the level `lvl`: the
exponent of the coordinate `j` is geometric with ratio `exp (-β lvl j)`, so it has the mean
`1 / (exp (β lvl j) - 1)`, and the coordinate has the weight `p ^ j`. For `lvl j = j p ^ j` this
is the mean of the weight `U` of `New.Vojta.AuxiliaryPolynomial.Gibbs`. -/
def gibbsMeanWeight (p : ℕ) (lvl : ℕ → ℕ) (β : ℝ) (m : ℕ) : ℝ :=
  ∑ i ∈ range m, (p : ℝ) ^ (i + 1) / (Real.exp (β * lvl (i + 1)) - 1)

/-- **The logarithm is the best a stable level allows.** For every stable level with `p ≤ lvl 1`
and every `β > 0` the Gibbs mean of the weight of the coordinates `1, …, m` is at most
`(1 + log m) / β`. So the differential degree that the count affords, this mean in units of
`p ^ m`, is `O(log m)` in the unit `1 / (β p ^ m)` whatever stable level is used. -/
theorem IsStable.gibbsMeanWeight_le (h : IsStable p lvl) (h1 : p ≤ lvl 1) {β : ℝ} (hβ : 0 < β)
    (m : ℕ) : gibbsMeanWeight p lvl β m ≤ (1 + Real.log m) / β := by
  have hp0 : (0 : ℝ) < p := mod_cast hp.out.pos
  have term (i : ℕ) : (p : ℝ) ^ (i + 1) / (Real.exp (β * lvl (i + 1)) - 1) ≤
      ((i + 1 : ℕ) : ℝ)⁻¹ / β := by
    have level_le : (((i + 1) * p ^ (i + 1) : ℕ) : ℝ) ≤ lvl (i + 1) :=
      mod_cast h.levelWeight_le h1 (i + 1)
    push_cast at level_le
    have pow_pos' : (0 : ℝ) < (p : ℝ) ^ (i + 1) := by positivity
    have arg_pos : 0 < β * lvl (i + 1) := mul_pos hβ (lt_of_lt_of_le (by positivity) level_le)
    have exp_sub : β * lvl (i + 1) ≤ Real.exp (β * lvl (i + 1)) - 1 := by
      linarith [Real.add_one_le_exp (β * lvl (i + 1))]
    calc (p : ℝ) ^ (i + 1) / (Real.exp (β * lvl (i + 1)) - 1)
      _ ≤ (p : ℝ) ^ (i + 1) / (β * lvl (i + 1)) := by gcongr
      _ ≤ (p : ℝ) ^ (i + 1) / (β * (((i : ℝ) + 1) * (p : ℝ) ^ (i + 1))) := by gcongr
      _ = ((i + 1 : ℕ) : ℝ)⁻¹ / β := by push_cast; field_simp
  calc gibbsMeanWeight p lvl β m
    _ ≤ ∑ i ∈ range m, ((i + 1 : ℕ) : ℝ)⁻¹ / β := sum_le_sum fun i _ ↦ term i
    _ = (harmonic m : ℝ) / β := by simp [harmonic, sum_div]
    _ ≤ (1 + Real.log m) / β := by gcongr; exact harmonic_le_one_add_log m

end Abc.StableLevel

/-- info: 'Abc.StableLevel.IsStable.gibbsMeanWeight_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Abc.StableLevel.IsStable.gibbsMeanWeight_le

/-- info: 'Abc.StableLevel.isStable_levelWeight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Abc.StableLevel.isStable_levelWeight
