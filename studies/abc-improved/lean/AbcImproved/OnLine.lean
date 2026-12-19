-- Isolated Wave 3A variant of New.Vojta.Abc.WittVanishingOnLine (abc-lean, Apache-2.0).
import AbcImproved.Vanishing
import New.WittVanishing.JetElimination.Main
import New.Vojta.Abc.Chart

/-!
# The abc inequality from a polynomial that imitates a differential form

This file applies the Witt vanishing theorem on the line, for
`Abc.SlopeOne` and `Abc.SlopeTwo`. Let `x ≠ 0, 1` have large height `h` and logarithmic radical
`rad`. For each large prime `p` let `P ≠ 0`, a polynomial in Witt coordinates `x₀, …, x_m` mod `p`,
have at most the poles of `f(x) (dx) ^ D` for a general `f` of degree `j`, written `dx ^ D x ^ j`
(`FormBounds.ImitatesDifferential`).

*Over `ℚ`, slope one.* At each place write `x = c + U ^ k w` with `c = 0, 1` and `|k| ≤ r`
(`Chart`). The chart has the integral coordinates `z = (U, w)`, and the form has a *denominator*
`U ^ ν`, the factor that makes it integral; for `dx` and `k ≠ 0`, `ν = 1 - k`. As one number serves
as `U` at all places, there is a rounding error `O(h / r)`. Let `X` (`FormBounds.bound`) bound all
parameters. The main result, at the end (`FormBounds.mul_absLogHeight₁_lt_mul_logRadical_add`), is
`(D - j) h < D (rad + 96 h / r)`, for `j < D`.
1. The multipliers `U ^ (X ^ 2 ν + X)` clear the coefficients of `Q(x + η)`, a Witt sum, of weight
   at most `p ^ m` in `η`, where `Q = P ^ X ^ 2` (`clearsPoles`).
2. If the bound fails, the mean of `log |U ^ ν|_v` is at least `2 h / r`, and the multipliers have
   the surplus `g = 64 h` (`hasLargeMultipliers`). The theorem gives a *vanishing chain*: a point in
   Witt vectors mod a large `p`, with sets `T 0`, `T 1` of valuations in characteristic `p`, such
   that what is cleared on `T 0` is very small on `T 1`. So these coefficients are small on `T 1`.
3. `Q(x)` alone is one equation in `m + 1` unknowns; with the derivatives, elimination leaves an
   approximate equation for `x₀`. Carries make this possible: `(x + η)₁` has
   the term `-x₀ ^ (p - 1) η₀`, so `x₁` has weight `p` but a term of weight one in `η` where
   `x₀ ≠ 0` (`JetElimination.Main`). So `x₀` has no pole on `T 1` (`coeff_zero_le_one`).
4. Add a second family, with the multipliers `x ^ X` and `1` (inside `Atlas.affineAbsLogHeight_lt`).
   It clears `1` on `T 1`, which no chain allows, so its surplus `X h` is below `64 h`
   (`mul_absLogHeight₁_lt`). This is absurd, as `X ≥ 64`.
"Degrees and thresholds" is bookkeeping.

*Over a number field `F`* integrality is read in a subring with a modulus `I`, whose elements are
assumed to have small interpolants (`SmallInterpolantsAbove`). Charts have `w = a + b` and an
exponent `i < e` (`Chart`; over `ℚ` take `e = 1`, `i = 0`, `a = 0`; only slope two uses `e > 1`,
with `m = 1`). Then `(D - j) h < D (rad + avg δ + 96 h / r)`, where `δ_v = (ord I - ord π)⁺`,
provided that `log (|D_F| N(I)) / [F : ℚ] ≤ 3 e h / r`.

Witt vectors have the length (*depth*) `m + 1`. `V` is a valuation in characteristic `p`, and
`V.bound` bounds the size of the point there. Glossaries: `Abc.Centre`, `WittVanishing.Atlas.Basic`.
-/

open MvPolynomial WittJet Real Module NumberField WittVanishing WittVanishing.Atlas OrderWithModulus
  Size
open WittVector (ghostComponent)

noncomputable section

namespace Abc

/-- The parameters of the proof of an abc inequality with the factor `D / (D - j)` on the radical.
It uses for each large prime `p` an auxiliary polynomial in the coordinates `x₀, …, x_m` of a Witt
vector (`ImitatesDifferential`) that imitates `dx ^ D` times a polynomial of degree `j`, with
`x₁, …, x_m` in the role of derivatives of `x`. All parameters are bounded by one number `X`, so
that over `ℚ` the threshold for the height is a power of `X`. Slope two takes `m = 1`, `D = 2`,
`j = 1` and `e = r`, for the form `dx ^ 2 x`. Slope one takes `m = 2 ^ l`, `D = r`, `j = 2900` and
`e = 1`. -/
structure FormBounds where
  /-- The index of the last Witt coordinate. -/
  m : ℕ
  /-- The exponents of the form `dx ^ D x ^ j`. -/
  (D j : ℕ)
  /-- The changes of coordinate `x = c + U ^ k w` (`Chart`) have `|k| ≤ r`, and `U ^ e` lies in the
  modulus of the ring in which their coordinates take values. -/
  (r e : ℕ)
  e_pos : 0 < e
  e_le : e ≤ r

namespace FormBounds

variable (B : FormBounds) (A : Type) [CommRing A]

/-- A common bound for the parameters, written `X` in the comments. The factor `64` lets `X` absorb
absolute constants, and `m e` is the loss in taking a root of `U ^ (i + 1)`
(`wittSizeLE_zpow_neg`). -/
def bound : ℕ := 64 * (B.r + B.m * B.e + (B.D + B.j))

/-- The jet polynomial `P ≠ 0` over `𝔽̄_p`, of degree at most `D + j`, has at every valuation at
most the poles of the differential form `dx ^ D x ^ j`; we say that it *imitates* the form.
Precisely, take a change of coordinate `x = c + U ^ k w` (`Chart`), under which the form has the
denominator `U ^ ν` (`Chart.poleExponent`). If the four vectors that the chart takes to be integral
(`Chart.localInteger`) have size `s ≥ 0`, then `U₀ ^ (ν p ^ m) P(x)` is bounded like a polynomial of
degree `X ^ 2` in them, where `U₀` is the coordinate `0` of `U` and `X = B.bound`. So for `s = 0`
this product is integral. For `i = 0` and `a = 0`, the case of `ℚ`, the four vectors are `0`, `U`,
`w`, `w`. The parameters `m, D, j, r, e` are those of `B`. -/
structure ImitatesDifferential {p : ℕ} [Fact p.Prime] (P : JetRing 𝔽̄_[p] Unit (B.m + 1)) :
    Prop where
  ne_zero : P ≠ 0
  degree : P ∈ totalWeightLE p 𝔽̄_[p] _ ((B.D + B.j) * p ^ B.m)
  /-- The bound for `P(x)` in the chart `f`, at a valuation `v` of an `𝔽̄_p`-algebra `S`; sizes
  are those of `WittSizeLE`. The first factor, a ghost component, is `U₀ ^ (ν p ^ m)`, the second
  is `P(c + U ^ k w)`, and the logarithm of the value of the product is at most `X ^ 2 s p ^ m`. -/
  value_mem (f : Chart B.r B.e) ⦃S : Type⦄ [CommRing S] [Algebra 𝔽̄_[p] S] [CharP S p]
    (v : Valuation S NNReal) (U : (WittVector p S)ˣ) (a w : WittVector p S)
    {s : ℝ} (hs : 0 ≤ s)
    (size : ∀ l, v.WittSizeLE 𝔽̄_[p] (B.m + 1) s (f.localInteger a U.val w l)) :
    ghostComponent B.m (U ^ f.poleExponent B.D B.j).val *
        WittJet.eval 𝔽̄_[p] _ (fun _ ↦ Nat.cast f.c + (U ^ f.k.val).val * w) P ∈
      v.ball 𝔽̄_[p] (B.bound ^ 2 * s * p ^ B.m)

/-- The list of all changes of coordinate `x = c + U ^ k (a + b)` (`Chart`), written as polynomials
in the variables `x, y, u` (`.X (.inl 0)`, …) and `u⁻¹`. No weights are
used (`coordWeight` and `γ` are `0`). Over `ℚ` only the charts with `i = 0`, `a = 0` are needed:
for `U = u` the coordinates are `0`, `u`, `w`, `w` with `w = (x - c) u ^ (-k)`, and `y` is idle.
In general a chart lists the numbers `a`, `U ^ (i + 1)`, `U ^ i b`, `b ^ (i + 1)` that are integral
at a place that uses it (`coord`), and its multiplier `U ^ (X ^ 2 ν + X)`, for the number
`X = B.bound` (`unitVarPow` is a power of `U`). Here `U ^ ν` is a denominator for `dx ^ D x ^ j`
(`Chart.poleExponent`), so `U ^ (X ^ 2 ν)` is one for the `X ^ 2`-th power. The extra `U ^ X` is
at most the radius of the disc on which Cauchy's estimate bounds the Taylor coefficients of order at
most one (`clearsPoles`). -/
abbrev chartFamily : ChartFamily A (Fin 3 ⊕ Unit) where
  ChartIndex := Chart B.r B.e
  CoordIndex := Fin 4
  coord f := f.localInteger (Nat.cast f.shifted * .X (.inl 1)) (unitVarPow A 2 () f.scaled 1)
    ((.X (.inl 0) - Nat.cast f.c) * unitVarPow A 2 () f.scaled (-f.k))
  coordWeight := 0
  multiplier f := unitVarPow A 2 () f.scaled (B.bound ^ 2 * f.poleExponent B.D B.j + B.bound)
  γ := 0

/-- The atlas to which the Witt vanishing theorem is applied. It has the variables `x, y, u`, of
which the scale `u` is inverted (`den`), and one family, the changes of coordinate `chartFamily`. -/
abbrev atlas : Atlas A (Fin 3) Unit where
  J := Unit
  den _ := .X 2
  chartFamily _ := B.chartFamily A

variable {A} in
/-- The point of the atlas with coordinates `x, y, u`, and the inverse of `u`. -/
abbrev point (x y : A) (u : Aˣ) : Fin 3 ⊕ Unit → A := Sum.elim ![x, y, u] fun _ ↦ u⁻¹.val

variable {B A}

section Values

variable {R : Type} [CommRing R] (φ : A →+* R) (x y : R) (u : Rˣ) (f : Chart B.r B.e)

theorem eval₂_point_unitVarPow (n : ℤ) :
    eval₂ φ (point x y u) (unitVarPow A 2 () f.scaled n) = (f.scale u ^ n).val :=
  eval₂_unitVarPow _ n φ u rfl rfl

theorem eval₂_coord (l) : eval₂ φ (point x y u) ((B.chartFamily A).coord f l) =
    f.localInteger (f.shifted.val * y) (f.scale u).val (f.coordinate x u) l := by
  fin_cases l <;> simp [Chart.localInteger, Chart.coordinate, eval₂_point_unitVarPow, -zpow_neg]

end Values

/-! ### Degrees and thresholds -/

variable (B)

theorem r_pos : 0 < B.r := B.e_pos.trans_le B.e_le

theorem mul_le_bound : 64 * (B.r + B.m + (B.D + B.j)) ≤ B.bound := by
  grw [bound, ← Nat.le_mul_of_pos_right B.m B.e_pos]

theorem le_bound : 64 ≤ B.bound := by linarith [B.mul_le_bound, B.r_pos]

theorem pow_mono {i j : ℕ} (le : i ≤ j := by omega) : B.bound ^ i ≤ B.bound ^ j :=
  Nat.pow_le_pow_right (by linarith [B.le_bound]) le

/-- A bound for the degrees and the logarithmic `ℓ¹`-norms of the polynomials of the atlas
(`sizeLE`). It is so large that its square exceeds the degree that elimination gives
(`coeff_zero_le_one`). -/
abbrev sizeBound : ℕ := B.bound ^ (2 * B.m + 7)

theorem bound_le_sizeBound : B.bound ≤ B.sizeBound := Nat.le_self_pow (by omega) _

/-- A bound for the width of the atlas (`Atlas.width`), the number of variables that the Witt
vanishing theorem needs for its charts. There are about `16 r e` charts, each of which takes six. -/
abbrev widthBound : ℕ := 160 * (B.r * B.e)

/-- The width of the atlas is at most `widthBound - 5`. The room `5` is what a bound for the height
of one more polynomial takes (`Atlas.affineAbsLogHeight_lt`). -/
theorem width_add_le : (B.atlas A).width + 5 ≤ B.widthBound := by
  -- A chart is a choice of the centre, of `k`, of `i` and of two switches.
  have card_eq : Fintype.card (Chart B.r B.e) = 2 * ((2 * B.r + 1) * (B.e * (2 * 2))) := by
    rw [← Fintype.card_congr (proxy_equiv% (Chart B.r B.e))]
    simp [show (B.r + 1 + B.r : ℤ).toNat = 2 * B.r + 1 by omega]
  -- Each chart counts `4 + 2` in the width, for its four coordinates.
  have width_eq : (B.atlas A).width = 7 + Fintype.card (Chart B.r B.e) * 6 := by simp [width]
  have e_le : B.e ≤ B.r * B.e := Nat.le_mul_of_pos_left _ B.r_pos
  linarith [B.e_pos]

/-- In a chart `x = c + U ^ k w`, with the denominator `U ^ ν` for `dx ^ D x ^ j`, the sum of `|ν|`
and `(r + 1) (D + j)` is at most `X ^ 2`, for `X = B.bound`. -/
theorem natAbs_poleExponent_add_le (f : Chart B.r B.e) :
    (f.poleExponent B.D B.j).natAbs + (B.r + 1) * (B.D + B.j) ≤ B.bound ^ 2 := by
  -- Both `|k|` and the number `i + min |k| 1 ≤ e` of simple poles are at most `r`.
  have k_le : f.k.val.natAbs ≤ B.r := by grind
  have poles_le : f.i + min f.k.val.natAbs 1 ≤ B.r := by grind [B.e_le]
  calc _ ≤ B.D * B.r + B.r * (B.D + B.j) + (B.r + 1) * (B.D + B.j) := by
        grw [Chart.poleExponent, natAbs_poleOrder_le le_self_add fun _ ↦ k_le, poles_le]
        simp
    _ ≤ (3 * B.r + 1) * (B.D + B.j) := by linarith [(B.j * B.r).zero_le]
    _ ≤ B.bound * B.bound := by gcongr <;> linarith [B.mul_le_bound, B.le_bound]
    _ = B.bound ^ 2 := (sq _).symm

/-- The degree in `U` and `w` of `U ^ ν P(c + U ^ k w)`, for `P` of degree `D + j`, is at most
`ν + (r + 1) (D + j)`; so it is at most the `X ^ 2` of `ImitatesDifferential`. -/
theorem poleExponent_add_le (f : Chart B.r B.e) :
    (f.poleExponent B.D B.j + (B.r + 1) * (B.D + B.j) : ℝ) ≤ B.bound ^ 2 :=
  mod_cast by grind [B.natAbs_poleExponent_add_le f]

theorem pow_four_add_le_sizeBound : B.bound ^ 4 + 2 * B.bound ≤ B.sizeBound :=
  calc _ ≤ 3 * B.bound ^ 4 := by linarith [B.pow_mono (i := 1) (j := 4)]
    _ ≤ B.bound * B.bound ^ 4 := Nat.mul_le_mul_right _ (by linarith [B.le_bound])
    _ ≤ _ := (pow_succ' ..).ge.trans B.pow_mono

/-- Elimination from a polynomial of degree `B.bound ^ 3` in the `m + 1` coordinates of one Witt
vector gives a degree below `sizeBound ^ 2`, the order of decay in `coeff_zero_le_one`. -/
theorem eliminationDegree_lt :
    eliminationDegree (Fintype.card Unit * (B.m + 1)) (B.bound ^ 3) < B.sizeBound ^ 2 := by
  have le_bound : B.m + 64 ≤ B.bound := by linarith [B.mul_le_bound, B.r_pos]
  have base_le : (B.m + 1) * B.bound ^ 3 + 2 ≤ B.bound ^ 4 :=
    calc _ ≤ (B.m + 3) * B.bound ^ 3 := by linarith [B.pow_mono (i := 0) (j := 3)]
      _ ≤ B.bound * B.bound ^ 3 := Nat.mul_le_mul_right _ (by omega)
      _ = _ := (pow_succ' ..).symm
  calc _ = ((B.m + 1) * B.bound ^ 3 + 2) ^ (B.m + 3) := by simp [eliminationDegree]
    _ ≤ (B.bound ^ 4) ^ (B.m + 3) := Nat.pow_le_pow_left base_le _
    _ < (B.bound ^ (2 * B.m + 7)) ^ 2 := by
        rw [← pow_mul, ← pow_mul]
        exact Nat.pow_lt_pow_right (by omega) (by omega)

/-- The four coordinates of a chart (`chartFamily`), as polynomials in `x, y, u, u⁻¹`, have integer
coefficients, degree at most `Y = sizeBound` and `ℓ¹`-norm at most `2 ^ Y`; we say that
they have *size* `Y`. No constants from `C` are needed. -/
theorem coord_mem_smallPolysOver (C : Set A) (f l) :
    (B.chartFamily A).coord f l ∈ smallPolysOver B.sizeBound C (Fin 3 ⊕ Unit) := by
  -- A power `U ^ n` has size `|n|`, a difference costs one more, and sizes add in a product.
  have r_pos := B.r_pos
  have mul_le := B.mul_le_bound
  let ball (N : ℕ) := smallPolysOver N C (Fin 3 ⊕ Unit)
  have mono {N N'} (le : N ≤ N') : ball N ⊆ ball N' := smallPolysOver_mono le subset_rfl
  let U := unitVarPow A (2 : Fin 3) () f.scaled
  let a : MvPolynomial (Fin 3 ⊕ Unit) A := Nat.cast f.shifted * .X (.inl 1)
  let w := (.X (.inl 0) - Nat.cast f.c) * U (-f.k)
  let b := w - a
  have a_mem : a ∈ ball 2 :=
    mul_mem_smallPolyValues_add (natCast_mem_smallPolyValues f.shifted.is_le)
      (X_mem_smallPolysOver _)
  have sub_mem : .X (.inl 0) - Nat.cast f.c ∈ ball 2 :=
    sub_mem_smallPolyValues_of_lt (X_mem_smallPolysOver _) (natCast_mem_smallPolyValues f.c.is_le)
      one_lt_two
  have w_mem : w ∈ ball (2 + B.r) :=
    mul_mem_smallPolyValues_add sub_mem (unitVarPow_mem_smallPolysOver _ (by grind))
  -- So `b` has size `r + 3 ≤ X`, and so has `U`.
  have b_mem : b ∈ ball B.bound := sub_mem_smallPolyValues_of_lt w_mem a_mem (by omega)
  have U_mem : U 1 ∈ ball B.bound := unitVarPow_mem_smallPolysOver _ (by omega)
  -- The local integers other than `a` are products of `i + 1 ≤ r ≤ X` factors `U` or `b`.
  have size_le : f.i.val * B.bound + B.bound ≤ B.sizeBound :=
    (B.pow_mono (i := 2)).trans' (by nlinarith [f.i.2, B.e_le])
  have form {P Q} (hP : P ∈ ball B.bound) (hQ : Q ∈ ball B.bound) :
      P ^ f.i.val * Q ∈ ball B.sizeBound :=
    mono size_le (mul_mem_smallPolyValues_add (pow_mem_smallPolyValues_mul hP _) hQ)
  change ![a, U 1 ^ f.i.val * U 1, U 1 ^ f.i.val * b, b ^ f.i.val * b] l ∈ _
  fin_cases l
  · exact mono (by omega) a_mem
  · exact form U_mem U_mem
  · exact form U_mem b_mem
  · exact form b_mem b_mem

/-- The polynomials of the atlas have integer coefficients, degree at most `Y = sizeBound` and
`ℓ¹`-norm at most `2 ^ Y`. -/
theorem sizeLE (C : Set A) : (B.atlas A).SizeLE B.sizeBound C := by
  have one_le : 1 ≤ B.sizeBound := B.pow_mono (i := 0)
  -- The size of a multiplier is the absolute value of its exponent.
  have exponent_le (f : Chart B.r B.e) :
      (B.bound ^ 2 * f.poleExponent B.D B.j + B.bound).natAbs ≤ B.sizeBound :=
    calc _ ≤ B.bound ^ 2 * (f.poleExponent B.D B.j).natAbs + B.bound :=
          (Int.natAbs_add_le ..).trans (by simp [Int.natAbs_mul])
      _ ≤ B.bound ^ 2 * B.bound ^ 2 + B.bound := by
          grw [le_of_add_le_left (B.natAbs_poleExponent_add_le f)]
      _ ≤ B.sizeBound := by linarith [B.pow_four_add_le_sizeBound]
  exact
    { den _ := smallPolysOver_mono one_le subset_rfl (X_mem_smallPolysOver 2)
      coord _ := B.coord_mem_smallPolysOver C
      mult _ f := unitVarPow_mem_smallPolysOver _ (exponent_le f) }

variable (F : Type) [Field F] [NumberField F]

/-- The height from which the abc inequality `mul_absLogHeight₁_lt_mul_logRadical_add` holds in the
number field `F`. It is the bound `Y ^ (211815584 (s + 3) ^ 2 a n) (1 + log [F : ℚ]) ^ (2 ^ 21 n)` of
the Witt vanishing theorem (`InVanishingRange.degree_le`, the source of the numerals) for the degree
`Y = sizeBound`, the width `a = widthBound`, Witt vectors of length `n = m + 1` and vanishing chains
(`VanishingChain`) of length `s = 2`. -/
def threshold : ℝ :=
  B.sizeBound ^ (211815584 * ((2 + 3) ^ 2 * B.widthBound * (B.m + 1))) *
    (1 + log (finrank ℚ F)) ^ (2 ^ 21 * (B.m + 1))

/-- The threshold is at least `1 + log [F : ℚ]` times any smaller power of `sizeBound`. -/
theorem pow_mul_le_threshold {n : ℕ} (le : n ≤ 211815584 * ((2 + 3) ^ 2 * B.widthBound * (B.m + 1))) :
    B.sizeBound ^ n * (1 + log (finrank ℚ F)) ≤ B.threshold F :=
  mul_le_mul (pow_le_pow_right₀ (mod_cast B.pow_mono (i := 0)) le)
    (le_self_pow₀ (one_le_one_add_log_finrank F) (by simp)) (by positivity) (by positivity)

/-- The height from which the abc inequality holds, in closed form. If `B.bound ≤ 2 ^ n`, then
`threshold` is at most `2 ^ E (1 + log [F : ℚ]) ^ s` for `E ≥ 2 ^ 41 n r e (m + 4) ^ 2` and
`s ≥ 2 ^ 21 (m + 1)`. -/
theorem threshold_le {n E s : ℕ} (bound_le : B.bound ≤ 2 ^ n)
    (exponent_le : 2 ^ 41 * n * (B.r * B.e) * (B.m + 4) ^ 2 ≤ E)
    (degree_le : 2 ^ 21 * (B.m + 1) ≤ s) :
    B.threshold F ≤ 2 ^ E * (1 + log (finrank ℚ F)) ^ s := by
  -- By definition the first factor of the threshold is `(B.bound ^ a) ^ b`.
  let a := 2 * B.m + 7
  let b := 211815584 * ((2 + 3) ^ 2 * (160 * (B.r * B.e)) * (B.m + 1))
  have mul_le : n * a * b ≤ E :=
    calc _ = 211815584 * 4000 * n * (B.r * B.e) * ((2 * B.m + 7) * (B.m + 1)) := by ring
      _ ≤ 2 ^ 40 * n * (B.r * B.e) * (2 * (B.m + 4) * (B.m + 4)) := by gcongr <;> omega
      _ ≤ E := by linarith
  have factor_le : (B.bound ^ a) ^ b ≤ 2 ^ E := by
    grw [bound_le, ← pow_mul, ← pow_mul, ← mul_assoc]
    exact Nat.pow_le_pow_right two_pos mul_le
  exact mul_le_mul (mod_cast factor_le) (pow_le_pow_right₀ (one_le_one_add_log_finrank F) degree_le)
    (by positivity) (by positivity)

variable {F} {R : OrderWithModulus F}

/-- **The Witt vanishing theorem applies to this atlas at all large heights `H`.**
`InVanishingRange` collects its hypotheses that do not mention the atlas: bounds for `H`, and small
interpolants. The arguments are the number of variables, the length `2` of the chain, the length
`m + 1` of Witt vectors, the degree bound `sizeBound`, and `0` for the size of the constants, of
which there are none. It is enough that `H` is at least `threshold` and, for `d = [F : ℚ]` and the
modulus `I` of `R ⊆ 𝓞 F`, that the surplus `H / sizeBound ^ 2` is at least twice
`8 (1 + log d) + log (|D_F| N(I)) / d`. The arithmetic input `supplied` says that, up to one factor,
the elements of `R` are values of small polynomials over `ℤ` whose derivatives of orders `1` to `m`
vanish at the point; its threshold `1` does not involve the discriminant. -/
theorem inVanishingRange (supplied : SmallInterpolantsAbove (B.m + 1) 1 R.toSubring) {H : ℝ}
    (large : B.threshold F ≤ H) (le_surplus : R.minkowskiThreshold ≤ H / B.sizeBound ^ 2 / 2) :
    InVanishingRange R B.widthBound 2 (B.m + 1) B.sizeBound 0 H where
  depth_pos := B.m.succ_pos
  mul_depth_le := calc 256 * (B.m + 1)
    _ ≤ B.bound ^ 2 := by nlinarith only [B.mul_le_bound, B.le_bound]
    _ ≤ _ := B.pow_mono
  width_mem.left := by linarith [mul_pos B.r_pos B.e_pos]
  width_mem.right := calc 160 * (B.r * B.e)
    _ ≤ B.bound ^ 2 := by nlinarith only [B.mul_le_bound, B.e_le, B.le_bound]
    _ ≤ _ := B.pow_mono
  coeffSize_nonneg := le_rfl
  degree_le := large
  -- There are no constants, and the threshold in `supplied` is one. So only a power of `sizeBound`
  -- is to be at most `H`, with `6464` for the `211815584` in the exponent of `threshold`.
  exists_threshold := ⟨1, le_rfl, supplied, by
    grw [← large, zero_add, one_le_one_add_log_finrank F]
    exact B.pow_mul_le_threshold F (by lia)⟩
  minkowskiThreshold_le := le_surplus

/-! ### No pole on a vanishing chain

Why a power of `P`: the number `X` bounds all parameters, and `P ^ X ^ 2` multiplies the gain
`2 h / r ≥ 128 h / X` by `X ^ 2`. Cauchy's estimate for its Taylor coefficients of weight at most
`p ^ m` loses only `U ^ X`, of mean order at most `X h(u) ≤ 64 X h`. So a *surplus* of at least
`64 h` remains.

The contradiction: the theorem gives a *vanishing chain*, a Witt vector `x` over an `𝔽̄_p`-algebra
and valuations at which these coefficients are very small. By elimination so is a nonzero polynomial
in `x₀`, and then `x₀` has no pole at these valuations. But a function without poles, here `x ^ X`,
has height below the surplus. -/

section Disc

open Valuation

variable {B} {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] [Algebra 𝔽̄_[p] S] [CharP S p]

/-- The field of constants, `𝔽̄_p`. -/
local notation "K" => 𝔽̄_[p]

/-- **A polynomial that imitates a differential is bounded on a small disc.** Let `x = c + U ^ k w`,
let the vectors `Chart.localInteger` have size `s ≥ 0` (`WittSizeLE`), and `U ^ (-k)` size `η`.
By `ImitatesDifferential`, `log |P(x)|` is at most `(X ^ 2 s - ν log |U₀|) p ^ m`, for the exponent
`ν` of the denominator. The same bound holds on the disc of radius `exp (-η)` about `x`. -/
theorem ImitatesDifferential.mem_ball_wittDiscNorm {P : JetRing K Unit (B.m + 1)}
    (hP : B.ImitatesDifferential P)
    (f : Chart B.r B.e) {v : Valuation S NNReal} {U : (WittVector p S)ˣ}
    {a w : WittVector p S} {s η : ℝ} (hs : 0 ≤ s)
    (size : ∀ l, v.WittSizeLE K (B.m + 1) s (f.localInteger a U.val w l))
    (inverse : v.WittSizeLE K (B.m + 1) η (U ^ (-f.k.val)).val) :
    P ∈ (v.wittDiscNorm (fun _ ↦ Nat.cast f.c + (U ^ f.k.val).val * w) (-η)).ball K
      ((B.bound ^ 2 * s - f.poleExponent B.D B.j * log (v (U.val.coeff 0))) * p ^ B.m) := by
  -- A move of `x` by `Z` of size `-η` moves `w` and `a` by `t = U ^ (-k) Z`, which is integral.
  -- Test this at the generic point `x + Z`, for the Gauss norm `V`; constants `φ` keep their sizes.
  set k := f.k.val
  set x := Nat.cast f.c + (U ^ k).val * w
  let φ := WittVector.map (p := p) (C : S →+* JetRing S Unit (B.m + 1))
  let V := v.polydiscNorm p (B.m + 1) fun _ : Unit ↦ -η
  let Z := genericWittPoint p S (B.m + 1) ()
  let U' := U.map φ.toMonoidHom
  let t := φ (U ^ (-k)).val * Z
  have move_le : V.WittSizeLE K (B.m + 1) s t := .mono
    ((inverse.map polydiscNorm_C).mul (wittSizeLE_genericWittPoint ())) (by simpa)
  have moved_size (l) :
      V.WittSizeLE K (B.m + 1) s (f.localInteger (φ a + t) U'.val (φ w + t) l) := by
    have const : V.WittSizeLE K (B.m + 1) s (φ (f.localInteger a U.val w l)) :=
      (size l).map polydiscNorm_C
    fin_cases l
    · exact const.add move_le
    -- The other local integers read only `U` and `w - a`.
    all_goals simpa [Chart.localInteger, φ, U'] using const
  have point_eq : Nat.cast f.c + (U' ^ k).val * (φ w + t) = φ x + Z := by
    have cancel : φ (U ^ k).val * φ (U ^ (-k)).val = 1 := by simp [← map_mul]
    have power_eq : (U' ^ k).val = φ (U ^ k).val := by rw [← map_zpow, Units.coe_map]; rfl
    simp only [power_eq, x, t, map_add, map_mul, map_natCast]
    linear_combination Z * cancel
  -- The scale keeps its value, so `ImitatesDifferential` bounds `P(x + Z)`. Its Gauss norm is the
  -- norm on the disc.
  have same : V (U'.val.coeff 0) = v (U.val.coeff 0) := by simp [V, U', φ]
  have value_mem : ghostComponent B.m (U' ^ f.poleExponent B.D B.j).val *
      WittJet.eval K _ (fun _ ↦ φ x + Z) P ∈ V.ball K (B.bound ^ 2 * s * p ^ B.m) :=
    point_eq ▸ hP.value_mem f V U' _ _ hs moved_size
  rw [mem_ball_wittDiscNorm_iff_translate, translate_eq_eval, sub_mul, ← same]
  exact ghostComponent_zpow_mul_mem_ball_iff.1 value_mem

/-- **The radius of the disc.** In a chart `x = c + U ^ k w` let `U ^ (i + 1)` have size `s ≥ 0`
(`WittSizeLE`), and let `p > r`. Then `U ^ (-k)` has size `X (2 s - log |U₀|)`, for
`X = B.bound`. -/
theorem wittSizeLE_zpow_neg (hp : B.r < p) (f : Chart B.r B.e) {v : Valuation S NNReal}
    {U : (WittVector p S)ˣ} {s : ℝ} (hs : 0 ≤ s)
    (power_le : v.WittSizeLE K (B.m + 1) s (U.val ^ (f.i.val + 1))) :
    v.WittSizeLE K (B.m + 1) (B.bound * (2 * s - log (v (U.val.coeff 0))))
      (U ^ (-f.k.val)).val := by
  -- Read `U` as a root of `U ^ (i + 1)` (`zpow_of_pow`). We have `L = log |U₀| ≤ s`.
  set k := f.k.val
  set L := log (v (U.val.coeff 0))
  have L_le : L ≤ s := power_le.log_le_of_pow hs
  have not_dvd : ¬p ∣ f.i + 1 := Nat.not_dvd_of_pos_of_lt (by simp) (by linarith [f.i.2, B.e_le])
  have root : v.WittSizeLE K (B.m + 1) (-k * L + B.m * (s - (f.i + 1) * L)) (U ^ (-k)).val := by
    simpa using power_le.zpow_of_pow not_dvd (-k)
  -- Both bounds hold as `|k| ≤ r`, `i + 1 ≤ e` and `r + m e ≤ X`.
  have ⟨lower, upper⟩ : (-k : ℝ) ≤ B.bound ∧ (k + B.m * (f.i + 1) : ℝ) ≤ B.bound :=
    mod_cast by grind [bound, Nat.mul_le_mul_left B.m f.i.2]
  refine root.mono ?_
  calc _ ≤ -k * s + (k + B.m * (f.i + 1)) * (s - L) := by linear_combination B.m * f.i * hs
    _ ≤ B.bound * s + B.bound * (s - L) := by gcongr
    _ = _ := by ring

/-- **The multipliers are denominators of the low Taylor coefficients of `P ^ X ^ 2`.** Take such a
coefficient at `x`, of weight at most `p ^ m`, and a chart `x = c + U ^ k (a + b)` with the
multiplier `U ^ n`. Then its product with `U₀ ^ (n p ^ m)` is integral at a valuation where `a`,
`U ^ (i + 1)`, `U ^ i b` and `b ^ (i + 1)` are (`ClearsPoles`), if `p > r`. This is Cauchy's
estimate on a small disc about `x`. Elimination (`jet_elimination`) asks for the weights below
`p ^ m`. Here `P` imitates the form (`ImitatesDifferential`). -/
theorem clearsPoles (hp : B.r < p) {P : JetRing K Unit (B.m + 1)} (hP : B.ImitatesDifferential P)
    {σ : A →+* WittVector p K} {z : Fin 3 ⊕ Unit → WittVector p S}
    (isPoint : (B.atlas A).IsPoint (baseChange S σ) z)
    (v : Valuation S NNReal) {I} (low : WittJet.monomialWeight p I ≤ p ^ B.m) :
    (B.chartFamily A).ClearsPoles (B.m + 1) (B.sizeBound ^ 2) σ z v
      ((WittJet.translate _ (fun _ ↦ z (.inl 0)) (P ^ B.bound ^ 2)).coeff I) := by
  obtain ⟨x, y, u, rfl⟩ : ∃ x y u, z = point x y u :=
    ⟨z (.inl 0), z (.inl 1), .mkOfMulEqOne (z (.inl 2)) (z (.inr ())) (by simpa using isPoint ()),
      by simp [funext_iff, Fin.forall_fin_succ, Units.mkOfMulEqOne]⟩
  -- Let the local integers of the chart, where `x = c + U ^ k w`, have size `s`.
  intro f _ _ s hs le
  let U := f.scale u
  let a := Nat.cast f.shifted * y
  let w := f.coordinate x u
  set k := f.k.val
  have x_eq : Nat.cast f.c + (U ^ k).val * w = x := by
    simp [U, w, k, Chart.coordinate, mul_left_comm _ (_ - _)]
  have size (l) : v.WittSizeLE K (B.m + 1) s (f.localInteger a U.val w l) := by
    simpa using! (eval₂_coord _ x y u f l).subst (le l)
  -- As `U ^ (i + 1)` has size `s`, the power `U ^ (-k)` has size `η = X (2 s - L)`, `L = log |U₀|`.
  let L := log (v (U.val.coeff 0))
  let η := B.bound * (2 * s - L)
  have power_le : v.WittSizeLE K (B.m + 1) s (U.val ^ (f.i.val + 1)) := size 1
  have η_nonneg : 0 ≤ η := mul_nonneg (by simp) (by linarith [power_le.log_le_of_pow hs])
  have inverse : v.WittSizeLE K (B.m + 1) η (U ^ (-k)).val := wittSizeLE_zpow_neg hp f hs power_le
  -- So `P` is at most `exp μ` on the disc of radius `exp (-η)` about `x`. By Cauchy's estimate a
  -- coefficient `G` of `P ^ X ^ 2` of weight at most `p ^ m` is at most `exp (X ^ 2 μ + η p ^ m)`.
  let ν := f.poleExponent B.D B.j
  let μ := (B.bound ^ 2 * s - ν * L) * p ^ B.m
  have disc : P ∈ (v.wittDiscNorm (fun _ ↦ x) (-η)).ball K μ := by
    simpa only [k, x_eq] using hP.mem_ball_wittDiscNorm f hs size inverse
  let G := (WittJet.translate _ (fun _ ↦ x) (P ^ B.bound ^ 2)).coeff I
  have cauchy : G ∈ v.ball K (B.bound ^ 2 * μ + p ^ B.m * η) := by
    refine ball_mono ?_ (mem_ball_wittDiscNorm.1 (pow_mem_ball disc (B.bound ^ 2)) I)
    grw [mul_neg, sub_neg_eq_add, low]
    simp
  -- The multiplier `U ^ n` contributes the factor `|U₀| ^ (n p ^ m) = exp (n L p ^ m)`.
  let n : ℝ := B.bound ^ 2 * ν + B.bound
  -- It cancels the terms in `L`, and the remaining degree is below that of the chain.
  have cancel := calc B.bound ^ 2 * μ + p ^ B.m * η + n * L * p ^ B.m
    _ = (B.bound ^ 4 + 2 * B.bound) * s * p ^ B.m := by ring
    _ ≤ B.sizeBound ^ 2 * s * p ^ B.m := by
        gcongr
        exact mod_cast B.pow_four_add_le_sizeBound.trans (Nat.le_self_pow two_ne_zero _)
  -- So `U₀ ^ (n p ^ m) G` is at most `exp (sizeBound ^ 2 s p ^ m)`, which is the claim.
  rw [eval₂_point_unitVarPow]
  refine ghostComponent_zpow_mul_mem_ball_iff.2 (ball_mono (le_sub_iff_add_le.2 ?_) cauchy)
  simpa [n] using cancel

end Disc

variable {B}
  (forms : ∀ (p : ℕ) [Fact p.Prime], B.r < p → ∃ P : JetRing 𝔽̄_[p] Unit (B.m + 1),
    B.ImitatesDifferential P)

include forms in
open Valuation in
/-- **After the first round `x₀` has no pole.** A vanishing chain `𝒯` is a point `x, y, u` with
coordinates in the Witt vectors of an `𝔽̄_p`-algebra, with sets `T 0, T 1, …` of valuations; a
polynomial of degree at most `k = sizeBound ^ 2` in the Witt coordinates that has the multipliers of
a family as denominators on `T 0` is very small on `T 1`. If `p > k` and some polynomial imitates
the form at each prime above `r` (`forms`), then `x₀` is integral at each member `V` of `T 1`. -/
theorem coeff_zero_le_one (𝒯 : (B.atlas A).VanishingChain (B.m + 1) 2 (B.sizeBound ^ 2))
    (hp : B.sizeBound ^ 2 < 𝒯.p) {V} (hV : V ∈ 𝒯.T 1) :
    V.v ((𝒯.x (.inl 0)).coeff 0) ≤ 1 := by
  -- The low Taylor coefficients of `Q = P ^ X ^ 2` at `x` decay. By elimination so does `G(x₀)`,
  -- for a polynomial `G ≠ 0`, which cannot happen at a pole.
  let k := B.sizeBound ^ 2
  let x := 𝒯.x (.inl 0)
  let N := B.bound ^ 3
  let κ := eliminationDegree (Fintype.card Unit * (B.m + 1)) N
  have N_pos : 0 < N := B.pow_mono (i := 0)
  have κ_lt : κ < k := B.eliminationDegree_lt
  have N_lt : N < k := (le_eliminationDegree (by simp) N).trans_lt κ_lt
  have r_lt : B.r < 𝒯.p := by grind [B.mul_le_bound, Nat.le_self_pow three_ne_zero B.bound]
  obtain ⟨P, hP⟩ := forms 𝒯.p r_lt
  let Q := P ^ B.bound ^ 2
  let θ := 𝒯.p ^ B.m
  -- The degree of `Q` is at most `X ^ 2 (D + j) ≤ N`, and so is that of its Taylor coefficients.
  have degree_le : Q ∈ totalWeightLE 𝒯.p 𝔽̄_[𝒯.p] _ (N * θ) := by
    have weight_le : B.bound ^ 2 * ((B.D + B.j) * θ) ≤ N * θ := by
      grw [show B.D + B.j ≤ B.bound by linarith [B.mul_le_bound], ← mul_assoc, ← pow_succ]
    exact weightLE_mono weight_le (SetLike.pow_mem_graded _ hP.degree)
  let coeff (I) := (WittJet.translate _ (fun _ ↦ x) Q).coeff I
  have coeff_degree (I) : coeff I ∈ valuesDegreeLE (B.m + 1) k 𝒯.x := by
    unfold coeff
    rw [coeff_translate]
    exact valuesDegreeLE_mono N_lt.le <| valuesWeightLE_comp_le (fun _ ↦ _)
      (Submodule.mem_map_of_mem (hasseDeriv_mem_totalWeightLE degree_le le_self_add))
  have decay (I) (low : WittJet.monomialWeight 𝒯.p I ≤ θ) : coeff I ∈ V.decayGE k :=
    (𝒯.cleared () 0 _ (coeff_degree I) fun V _ ↦ clearsPoles r_lt hP 𝒯.isPoint V.v low).1 V hV
  -- In the terms of `jet_elimination`, `x` has size `h` and `Q` has order `θ` up to `exp (-k h θ)`.
  let h : ℝ := V.bound
  have size : V.v.WittSizeLE 𝔽̄_[𝒯.p] (B.m + 1) h x := V.le _
  have order : V.v.HasOrderAt (K := 𝔽̄_[𝒯.p]) (fun _ ↦ x) θ (θ * (N * h - k * h)) Q := by
    have le : -(k * h) * θ ≤ θ * (N * h - k * h) := by
      linarith [show 0 ≤ θ * (N * h) by positivity]
    exact fun I low ↦ ball_mono (mod_cast le) (decay I low.out.le)
  obtain ⟨G, G_ne, -, eliminates⟩ :=
    jet_elimination N_pos (NeZero.pos θ) (pow_ne_zero _ hP.ne_zero) (κ_lt.trans hp) degree_le
  have value_mem : aeval (fun _ ↦ x.coeff 0) G ∈ V.v.ball 𝔽̄_[𝒯.p] (κ * h - k * h) :=
    eliminates 𝒯.S V.v V.bound.coe_nonneg (by positivity) (fun _ ↦ size) order
  -- Elimination loses `κ h`, and `κ + 1 ≤ k`. So `G(x₀)` is at most `1 / x₀`.
  have loss_le : (κ + 1 : ℝ) ≤ k := mod_cast κ_lt
  have size_le : κ * h - k * h ≤ -h := by linear_combination h * loss_le
  exact le_one_of_aeval_mem_ball G_ne (size.coeff_zero_mem B.m.succ_pos)
    (ball_mono size_le value_mem)

include forms in
/-- **Large multipliers bound the height of `x`.** Let `R` be as in `inVanishingRange`, and let `g`
be at least `threshold` and twice the Minkowski threshold for the modulus of `R`. Let the point
`z = (x, y, u)` have heights at most `g`, and let each place have a chart with integral
coordinates, such that the mean of
`log |λ|_v` for their multipliers `λ` is at least `g`, the *surplus* (`gains`). Then `X = B.bound`
times the height of `x` is below `g`, given polynomials that imitate the form (`forms`). -/
theorem mul_absLogHeight₁_lt (supplied : SmallInterpolantsAbove (B.m + 1) 1 R.toSubring) {g : ℝ}
    (large : B.threshold F ≤ g) (le_surplus : 2 * R.minkowskiThreshold ≤ g) {z : Fin 3 ⊕ Unit → F}
    (gains : (B.atlas (𝓞 F)).HasLargeMultipliers R g g z) :
    B.bound * absLogHeight₁ (z (.inl 0)) < g := by
  -- The Witt vanishing theorem applies with the bound `H = sizeBound ^ 2 g` for heights.
  let H : ℝ := B.sizeBound ^ 2 * g
  have one_le : (1 : ℝ) ≤ B.sizeBound ^ 2 := one_le_pow₀ (mod_cast B.pow_mono (i := 0))
  have le_H : g ≤ H := le_mul_of_one_le_left (by linarith [R.minkowskiThreshold_nonneg]) one_le
  have surplus_eq : H / B.sizeBound ^ 2 = g := mul_div_cancel_left₀ _ (by positivity)
  have range : InVanishingRange R B.widthBound 2 (B.m + 1) B.sizeBound 0 H :=
    B.inVanishingRange supplied (large.trans le_H) (by linarith)
  -- The polynomial `μ = x ^ X` has the size allowed for those of the atlas.
  let μ : MvPolynomial (Fin 3 ⊕ Unit) (𝓞 F) := .X (.inl 0) ^ B.bound
  have μ_mem : μ ∈ smallPolysOver B.sizeBound (R.logHouseBall 0) _ :=
    smallPolysOver_mono B.bound_le_sizeBound subset_rfl (X_pow_mem_smallPolysOver ..)
  -- In every chain `x` has no pole after the first round, and neither has `μ`.
  have no_pole (𝒯 : (B.atlas (𝓞 F)).VanishingChain (B.m + 1) 2 (B.sizeBound ^ 2))
      (hp : B.sizeBound ^ 2 < 𝒯.p) (V) (hV : V ∈ 𝒯.T 1) : V.v ((𝒯.value μ).coeff 0) ≤ 1 := by
    simpa [μ, ← WittVector.constantCoeff_apply] using
      pow_le_one' (coeff_zero_le_one forms 𝒯 hp hV) B.bound
  -- A function without poles has height below the surplus; apply this to the one function `μ`.
  calc _ = affineAbsLogHeight fun _ : Fin 1 ↦ aeval z μ := by
        simp [μ, ← absLogHeight₁_eq_affineAbsLogHeight]
    _ < H / B.sizeBound ^ 2 := affineAbsLogHeight_lt range (B.sizeLE _) B.width_add_le
        (gains.mono le_H surplus_eq.le) (fun _ ↦ μ_mem) fun 𝒯 hp V hV _ ↦ no_pole 𝒯 hp V hV
    _ = g := surplus_eq

/-! ### The abc inequality from an auxiliary polynomial -/

/-- **Small denominators give the hypothesis of the Witt vanishing theorem**
(`HasLargeMultipliers`). Let `x, y, u` have heights at most `g`, and let each place `v` have a chart
`f v` whose local integers are integral there (`IsValidAt`). If the denominators `U ^ ν` of
`dx ^ D x ^ j` have mean order at most `-2 g / X`, the order being `-log |·|_v`, then the
multipliers have the surplus `g`: the mean of `log |U ^ (X ^ 2 ν + X)|_v` is at least that. -/
theorem hasLargeMultipliers {x y : F} {u : Fˣ} {f : Place F → Chart B.r B.e} {g : ℝ}
    (valid : ∀ v, (f v).IsValidAt R x y u v) (height_le : ∀ l, absLogHeight₁ (![x, y, u] l) ≤ g)
    (cost_le : B.bound * placeAverage (fun v ↦ (f v).poleExponent B.D B.j * (f v).order u v) ≤
      -(2 * g)) :
    (B.atlas (𝓞 F)).HasLargeMultipliers R g g (point x y u) := by
  have g_nonneg : 0 ≤ g := (absLogHeight₁_nonneg _).trans (height_le 0)
  let o (v : Place F) := (f v).order u v
  let ν (v : Place F) := (f v).poleExponent B.D B.j
  -- The mean order of the scale is at most the height of `u`.
  have o_le (v : Place F) : o v ≤ log⁺ (v.abs u⁻¹.val) := by
    cases eq : (f v).scaled <;> simp [o, Chart.order, Chart.scale, eq, posLog_def]
  have finite : o.HasFiniteSupport := Chart.hasFiniteSupport_order f u
  have mean_le : placeAverage o ≤ g := by
    grw [placeAverage_mono o_le, ← absLogHeight₁_eq_placeAverage, ← height_le 2]
    simp
  -- The multiplier `μ` has `log |μ| = -X (X ν + 1) o`.
  let μ (v) := aeval (point x y u) ((B.chartFamily (𝓞 F)).multiplier (f v))
  have μ_eq (v) : μ v = ((f v).scale u ^ (B.bound ^ 2 * ν v + B.bound : ℤ)).val :=
    eval₂_point_unitVarPow ..
  have log_eq (v : Place F) : log (v.abs (μ v)) = -B.bound * (B.bound * (ν v * o v) + o v) := by
    simp [μ_eq, o, Chart.order, log_zpow]
    ring
  -- Its mean is `X ≥ 1` times the gain `2 g` less the loss `g`.
  have le_mean : 0 + g ≤ placeAverage fun v ↦ log (v.abs (μ v)) := by
    have one_le : (1 : ℝ) ≤ B.bound := mod_cast by linarith [B.le_bound]
    rw [funext log_eq, placeAverage_const_mul, placeAverage_add, placeAverage_const_mul]
    linear_combination (B.bound : ℝ) * (cost_le + mean_le) + g * one_le
  have near (v l) : R.IsNear 0 (aeval (point x y u) ((B.chartFamily (𝓞 F)).coord (f v) l)) v := by
    rw [aeval_def, eval₂_coord]
    exact valid v l
  exact
    { isPoint := by simp [IsPoint]
      height_le
      abs_coordWeight_le := by simp [g_nonneg]
      abs_γ_le := by simp [g_nonneg]
      exists_chart _ := ⟨f, near, fun v ↦ (μ_eq v).trans_ne (Units.ne_zero _), le_mean⟩ }

include forms in
/-- **The abc inequality from polynomials that imitate `dx ^ D x ^ j`**, for `j < D`. Let the height
`h` of `x ≠ 0, 1` be at least `threshold`, and let `log (|D_F| N(I)) / [F : ℚ] ≤ 3 e h / r`. Then
`(D - j) h < D (rad + avg δ + 96 h / r)`. The subring `R ⊆ 𝓞 F` with modulus `I` is as in
`inVanishingRange`, and `δ_v` is the order of `I` less that of a uniformiser, if positive
(`differentialOrder`). For `F = ℚ`, `R = ℤ` and `I = 1` the second hypothesis is empty and
`δ = 0`. -/
theorem mul_absLogHeight₁_lt_mul_logRadical_add (j_lt : B.j < B.D)
    (supplied : SmallInterpolantsAbove (B.m + 1) 1 R.toSubring)
    {x : F} (hx₀ : x ≠ 0) (hx₁ : x ≠ 1) (large : B.threshold F ≤ absLogHeight₁ x)
    (discr_le : (log (rootDiscr F) + placeAverage R.modulusSize) / B.e ≤
      3 * (absLogHeight₁ x / B.r)) :
    (B.D - B.j) * absLogHeight₁ x < B.D *
      (logRadical x + placeAverage (differentialOrder R.modulusSize) +
        96 * (absLogHeight₁ x / B.r)) := by
  -- Otherwise the multipliers have the surplus `64 h`, which is at most the height of `x ^ X`.
  set h := absLogHeight₁ x
  set ρ := h / B.r
  set rad := logRadical x + placeAverage (differentialOrder R.modulusSize)
  by_contra! excess : B.D * (rad + 96 * ρ) ≤ (B.D - B.j) * h
  set φ := R.minkowskiThreshold
  set L := 1 + log (finrank ℚ F)
  have h_nonneg : 0 ≤ h := absLogHeight₁_nonneg x
  have r_pos : (0 : ℝ) < B.r := mod_cast B.r_pos
  have h_eq : B.r * ρ = h := mul_div_cancel₀ h r_pos.ne'
  have r_le : (64 * B.r : ℝ) ≤ B.bound := mod_cast by linarith [B.mul_le_bound]
  -- The height is large against the Minkowski threshold `φ = 8 L + log (|D_F| N(I)) / [F : ℚ]`.
  have one_le : 1 ≤ L := one_le_one_add_log_finrank F
  have degree_le : 64 * L ≤ ρ := (le_div_iff₀ r_pos).2 <|
    calc 64 * L * B.r ≤ B.sizeBound ^ 1 * L := by
          grw [mul_right_comm, r_le, B.bound_le_sizeBound, pow_one]
      _ ≤ h := large.trans' <|
          B.pow_mul_le_threshold F (Nat.succ_le_of_lt (by positivity [B.e_pos, B.r_pos]))
  have ρ_le : ρ ≤ h := div_le_self h_nonneg (mod_cast B.r_pos)
  have φ_le : φ ≤ 4 * h :=
    calc φ = 8 * L + (log (rootDiscr F) + placeAverage R.modulusSize) := add_assoc ..
      _ ≤ 8 * L + B.r * (3 * ρ) := by grw [(div_le_iff₀' (mod_cast B.e_pos)).1 discr_le, B.e_le]
      _ ≤ 4 * h := by linarith [degree_le, ρ_le, h_eq]
  obtain ⟨y, u, f, height_le, valid, cost_le⟩ := Chart.exists_isValidAt_placeAverage_le
    (R := R) (D := B.D) (j := B.j) B.e_pos B.e_le hx₀ hx₁
  replace height_le (l) : absLogHeight₁ (![x, y, u] l) ≤ 64 * h :=
    (height_le l).trans (by linarith [φ_le, degree_le, ρ_le])
  have error_le : 3 * ρ + placeAverage R.modulusSize / B.e + 3 ≤ 8 * ρ := by
    grw [← log_rootDiscr_nonneg F, zero_add] at discr_le
    linarith [degree_le]
  -- The excess `96 D ρ` pays for the rounding error `48 (D + j) ρ`.
  have j_le : (B.j + 1 : ℝ) ≤ B.D := mod_cast j_lt
  have mean_le := calc placeAverage (fun v ↦ (f v).poleExponent B.D B.j * (f v).order u v)
    _ ≤ B.D * rad - (B.D - B.j) * h + 6 * (B.D + B.j) * (8 * ρ) := by grw [cost_le, error_le]
    _ ≤ -(48 * (B.D - B.j) * ρ) := by linarith [excess]
    _ ≤ -(2 * ρ) := by
        gcongr
        linarith
  -- As `X ≥ 64 r`, the multipliers have the surplus `64 h`. So `X h < 64 h`, but `X ≥ 64`.
  have gain : 64 * h ≤ B.bound * ρ := by grw [← r_le, mul_assoc, h_eq]
  have gains : (B.atlas (𝓞 F)).HasLargeMultipliers R (64 * h) (64 * h) (point x y u) :=
    hasLargeMultipliers valid height_le (by linear_combination (B.bound : ℝ) * mean_le + 2 * gain)
  have lt : B.bound * h < 64 * h :=
    mul_absLogHeight₁_lt forms supplied (by linarith) (by linarith) gains
  exact lt.not_ge (mul_le_mul_of_nonneg_right (mod_cast B.le_bound) h_nonneg)

end FormBounds

end Abc
