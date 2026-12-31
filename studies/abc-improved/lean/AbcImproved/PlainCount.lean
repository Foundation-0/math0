import AbcImproved.Tuned
import Lib.WittVector.SecondCoeff
import New.Vojta.AuxiliaryPolynomial.Level

/-!
# AbcImproved.PlainCount: the rational `abc` inequality from a count in two Witt coordinates

`AbcImproved.Tuned` takes its auxiliary polynomial from `Abc.exists_aux`, a polynomial in the Witt
coordinates `x₀, …, x_m` with `m = 2 ^ l`, and reaches the inner exponent `75` for the quadratic
`abc` inequality. This file proves that inequality with the inner exponent `59`
(`abc_quadratic`). It uses Witt vectors of length two (`m = 1`) and a count of monomials that can
be checked by hand. The Gibbs count of `Abc.exists_aux` (`New.Vojta.AuxiliaryPolynomial`) is not
used.

## What is counted

Let `p` be a prime and `K` a field of characteristic `p`. The unknown is a polynomial `P` in the
two Witt coordinates `x₀, x₁` of one vector. The monomial `x₀ ^ a x₁ ^ b` has the weight
`W = a + b p` and the level `L = b p`; the coordinate `x₁` plays the part of `dx`, and the level
counts its factors.

* *Unknowns.* The monomials with `W ≤ 35 p` and `W + L ≤ 59 p`, that is, with `b ≤ 29` and
  `a ≤ cap b`, where `cap b = (35 - b) p` for `b ≤ 24` and `cap b = (59 - 2 b) p` for
  `25 ≤ b ≤ 29`. There are `(575 + 25) p + 30 = 600 p + 30` of them.
* *Conditions.* At each of the centres `c = 0, 1` the coefficients of `P(c + x)` vanish at the
  monomials with `W < 24 p`, that is, with `b < 24` and `a < (24 - b) p`. There are `300 p` of
  them for each centre.

As `2 · 300 p < 600 p + 30`, some `P ≠ 0` satisfies all conditions (`exists_plain`). A translation
`x ↦ c + x` raises neither `W` (`WittJet.translate_mem_weightLE`) nor `W + L`
(`translate_mem_weightLE_add_levelWeight`, which is not upstream). So every term of `P(c + x)` has

* (T1) `W ≤ 35 p`,
* (T2) `W + L ≤ 59 p`,
* (T3) `24 p ≤ W`.

## Why this imitates `dx ^ 24 x ^ 11`

Take a chart `x = c + U ^ k w` in which `U` and `w` have size `s`, and put `log |U₀| = s - d`, so
that `d ≥ 0`. A term of weight `W` and level `L` of `P(c + x)` has at most the logarithmic size
`W (k (s - d) + s) + L τ`, where `τ = d` if `k ≠ 0` and `τ = 0` if `k = 0`
(`isIsobaricWithPole_zpow_mul`). The form `dx ^ 24 x ^ 11` allows `X ^ 2 s p - ν (s - d) p` with
`ν = 24 min |k| 1 - min (24 k) (35 k)`. The coefficients of `s` compare by (T1). Those of `d`
compare by (T3) if `k > 0`, as `L - 24 p ≤ W - 24 p ≤ (W - 24 p) k`, and by (T1) and (T2) if
`k < 0`, as `L - 24 p ≤ 35 p - W ≤ (35 p - W) |k|` (`exists_imitatesDifferential`).

## Why `e = 1`

The polynomial has monomials with up to `29` factors `x₁`, more than the `24` factors `dx` of the
form. In a chart with a denominator `U ^ i` for `dU` and `dw` each factor `x₁` costs a further
`i d`, and the form pays for only `24` of them. So the charts must have `i = 0`, that is, `e = 1`
(`formBounds`), which serves for `ℚ`. Upstream `Abc.SlopeTwo` can take `e = r` because its cubic
has at most two factors `x₁`, for the form `dx ^ 2 x`.

## Why `(24, 11)`

For a form `dx ^ D x ^ j` the same count has the unknowns with `W ≤ (D + j) p` and
`W + L ≤ (2 D + j) p`, and the conditions `W < D p`. The slope step
`FormBounds.mul_absLogHeight₁_lt_mul_logRadical_add_tight` gives the factor `2` on the radical if
`(r j + 48 (D + j) + 2) · 2 ≤ r D`, which needs `2 j < D`. For `(D, j) = (24, 11)` the count is
balanced in its leading term, `600 p` against `600 p`, and the unknowns win by `30`, one for each
value of `b`. The slope condition holds from `r = 1682` on, with equality there:
`(1682 · 11 + 48 · 35 + 2) · 2 = 40368 = 1682 · 24`. The parameter bound is
`64 (1682 + 1 + 35) = 109952 ≤ 2 ^ 17`, and the exponent of the threshold is
`17 · 9 · 211815584 · 25 · 160 · 1682 · 2 = 436079146240512000`, between `2 ^ 58` and `2 ^ 59`
(`certificate`).

Not formalised, checked by `scripts/verify_auxiliary_rank.py`: among the pairs `(D, j)` with
`D < 400` none gives less than `59` with this count and this certificate. Among those that give
`59` the pair `(24, 11)` has the least `D`. The pair with the least `D` for which the count has a
solution for every prime and `2 j < D` is `(15, 7)`; it needs `r ≥ 2116` and gives `60`.

## Main statements

* `Abc.PlainCount.sharp_rat_two`: `h(x) ≤ 2 rad(x) + 2 ^ 2 ^ 59` for `x ≠ 0, 1` in `ℚ`.
* `Abc.PlainCount.abc_quadratic`: `c ≤ exp (2 ^ 2 ^ 59) rad(a b c) ^ 2` for coprime positive
  integers with `a + b = c`.

The Witt vanishing theorem, the range constant `211815584` of `AbcImproved.Range` and the slope
step of `AbcImproved.Tuned` are used unchanged.
-/

open WittJet Real Module NumberField WittVanishing OrderWithModulus UniqueFactorizationMonoid

noncomputable section

namespace Abc

namespace PlainCount

/-! ### Witt vectors of length two

The two theorems of this section are copied from upstream `Abc.SlopeTwo`
(`New/Vojta/Abc/SlopeTwo.lean`, section `Roots`, at `lsernau/abc-lean@6b1a33c`), without change.
That module cannot be imported here, because it imports `New.Vojta.Abc.WittVanishingOnLine`, whose
names `AbcImproved.OnLine` reuses.

At a valuation `v` trivial on `K`, `v.WittSizeLE K n s z` says `|z_j| ≤ exp (p ^ j s)` for `j < n`.
For `t ≥ 0`, `z.IsIsobaricWithPole (v.ball K) 2 s t` says `|z₀| ≤ exp s` and
`|z₁| ≤ exp (p (s + t))`: the derivative `z₁` of `z` has a pole of logarithmic size at most `t`. -/

section Roots

open Valuation WittVector Real

variable {p : ℕ} [Fact p.Prime] {K S : Type} [Field K] [CommRing S] [Algebra K S]
  {v : Valuation S NNReal} [v.IsTrivialOn K] [CharP S p] {i : ℕ} {s : ℝ}

variable (not_dvd : ¬ p ∣ i + 1) (hs : 0 ≤ s) {d : ℝ} {u : (WittVector p S)ˣ}
  (eq : log (v (u.val.coeff 0)) = s - d) (hu : v.WittSizeLE K 2 s (u.val ^ (i + 1)))
include not_dvd hs eq hu

/-- **Leibniz's rule bounds the derivative of `b` by those of the forms in `u` and `b`.** Let `u`,
`b` be Witt vectors over `S`, `u` a unit, and write `|·|` for `v`. Let each `z` among `u ^ (i + 1)`,
`u ^ i b`, `b ^ (i + 1)` have `|z₀| ≤ exp s` and `|z₁| ≤ exp (p s)`, with `s ≥ 0` and `p ∤ i + 1`,
and define `d` by `log |u₀| = s - d`. Then `|b₀| ≤ exp s` and `|b₁| ≤ exp (p (s + τ))` for each
`τ ≥ i d`: the coordinate `b₁`, which plays `db`, exceeds the bound by the pole of `1 / u ^ i`.
Copied from upstream `Abc.SlopeTwo.isIsobaricWithPole_of_pow_mul`. -/
theorem isIsobaricWithPole_of_pow_mul {b : WittVector p S}
    (hub : v.WittSizeLE K 2 s (u.val ^ i * b))
    (hb : v.WittSizeLE K 2 s (b ^ (i + 1))) {τ : ℝ} (le_τ : i * d ≤ τ) :
    b.IsIsobaricWithPole (v.ball K) 2 s τ := by
  refine isIsobaricWithPole_two.2 ⟨mem_ball.2 (le_exp_of_log_le (hb.log_le_of_pow hs)), ?_⟩
  -- Let `t` be the one of `u` and `b` with the larger first coordinate, and use
  -- `t ^ i db = d(t ^ i b) - b d(t ^ i)`.
  obtain ⟨t, ht, htb, u_le, b_le⟩ : ∃ t : WittVector p S,
      v.WittSizeLE K 2 s (t ^ (i + 1)) ∧ v.WittSizeLE K 2 s (t ^ i * b) ∧
      v (u.val.coeff 0) ≤ v (t.coeff 0) ∧ v (b.coeff 0) ≤ v (t.coeff 0) := by
    obtain le | le := le_total (v (b.coeff 0)) (v (u.val.coeff 0))
    · exact ⟨u, hu, hub, le_rfl, le⟩
    · exact ⟨b, hb, by rwa [← pow_succ], le, le_rfl⟩
  set σ := log (v (t.coeff 0))
  have u_pos : 0 < v (u.val.coeff 0) := (apply_coeff_zero_ne_zero_of_mul_eq_one u.mul_inv).pos
  have ne : v (t.coeff 0) ≠ 0 := (u_pos.trans_le u_le).ne'
  have le_σ : s - d ≤ σ := eq ▸ log_le_log u_pos u_le
  -- As `t` is a root of `t ^ (i + 1)`, the power `t ^ i` has the size `s - σ`; and `|b₀| ≤ exp σ`.
  have power : v.WittSizeLE K 2 (s - σ) (t ^ i) :=
    (ht.pow_of_pow not_dvd ne i).mono (by push_cast; linarith)
  have b_mem : b.coeff 0 ∈ v.ball K σ := (NNReal.coe_le_coe.2 b_le).trans (le_exp_log _)
  -- So both terms on the right of Leibniz's rule are at most `exp (p s)`. Divide by `t₀ ^ (i p)`.
  have leibniz : (t.coeff 0 ^ i) ^ p * b.coeff 1 =
      (t ^ i * b).coeff 1 - b.coeff 0 ^ p * (t ^ i).coeff 1 := by
    rw [mul_coeff_one, pow_coeff_zero]
    ring
  have product : (t.coeff 0 ^ i) ^ p * b.coeff 1 ∈ v.ball K (p * s) := by
    rw [leibniz]
    refine sub_mem (by simpa using htb 1 one_lt_two) ?_
    simpa [← mul_add] using mul_mem_ball (pow_mem_ball b_mem p) (power 1 one_lt_two)
  have quotient : b.coeff 1 ∈ v.ball K (p * (s - i * σ)) := by
    simpa [mul_mem_ball_iff, ne, σ, mul_sub] using product
  refine ball_mono ?_ quotient
  grw [nsmul_eq_mul, ← le_σ]
  gcongr
  linarith [show 0 ≤ i * s by positivity]

/-- **The derivative of `u ^ k w`.** Let `u`, `a`, `w` be Witt vectors over `S`, `u` a unit, put
`b = w - a`, and write `|·|` for `v`. Let each `z` among `a`, `u ^ (i + 1)`, `u ^ i b`,
`b ^ (i + 1)` have `|z₀| ≤ exp s` and `|z₁| ≤ exp (p s)`, with `s ≥ 0` and `p ∤ i + 1`, and let
`log |u₀| = s - d` with `d ≥ 0`. Then for each integer `k` the vector `t = u ^ k w` has
`|t₀| ≤ exp σ` and `|t₁| ≤ exp (p (σ + τ))`, where `σ = k (s - d) + s`, and `τ = (i + 1) d` if
`k ≠ 0`, `τ = i d` if `k = 0`. In use `t = x - c` in a change of coordinate (`Chart`).
Copied from upstream `Abc.SlopeTwo.isIsobaricWithPole_zpow_mul`. -/
theorem isIsobaricWithPole_zpow_mul (hd : 0 ≤ d) {a w : WittVector p S} (ha : v.WittSizeLE K 2 s a)
    (hub : v.WittSizeLE K 2 s (u.val ^ i * (w - a))) (hb : v.WittSizeLE K 2 s ((w - a) ^ (i + 1)))
    (k : ℤ) : ((u ^ k).val * w).IsIsobaricWithPole (v.ball K) 2 (k * (s - d) + s)
      (i * d + (min |k| 1 : ℤ) * d) := by
  -- The derivatives of `a`, `b` and `u ^ k` have at most this pole `τ`. Use Leibniz's rule.
  set τ := i * d + (min |k| 1 : ℤ) * d
  have hτ : 0 ≤ τ := by positivity
  have pole_b : (w - a).IsIsobaricWithPole (v.ball K) 2 s τ :=
    isIsobaricWithPole_of_pow_mul not_dvd hs eq hu hub hb (le_add_of_nonneg_right (by positivity))
  have pole_w : w.IsIsobaricWithPole (v.ball K) 2 s τ := by
    -- Here `w = a + (w - a)`.
    simpa using (ha.withPole ball_mono hτ).add ball_mono hτ pole_b
  obtain rfl | ne := eq_or_ne k 0
  · simpa using pole_w
  -- For `k ≠ 0` read `u` as a root of `u ^ (i + 1)`, as in
  -- `(i + 1) d(u ^ k) / u ^ k = k d(u ^ (i + 1)) / u ^ (i + 1)`. This costs the excess of `s` over
  -- `log |u₀ ^ (i + 1)|`, which is at most `τ = (i + 1) d`.
  have excess_le : s - (i + 1) * (s - d) ≤ τ := by
    simp only [τ, min_eq_right (Int.one_le_abs ne), Int.cast_one]
    linarith [show 0 ≤ i * s by positivity]
  have root : v.WittSizeLE K 2 (k * (s - d) + τ) (u ^ k).val :=
    (hu.zpow_of_pow not_dvd k).mono (by simpa [eq] using excess_le)
  -- This bounds the derivative of `u ^ k`. The first coordinate is `u₀ ^ k`, without loss.
  have pole_u : (u ^ k).val.IsIsobaricWithPole (v.ball K) 2 (k * (s - d)) τ := by
    refine isIsobaricWithPole_two.2 ⟨?_, by simpa using root 1 one_lt_two⟩
    exact mem_ball.2 (le_exp_of_log_le (by rw [log_coeff_zero_zpow, eq]))
  exact pole_u.mul ball_mono hτ pole_w

end Roots

/-! ### Weights of monomials in two Witt coordinates -/

section Weight

open MvPolynomial WittVector

variable {p : ℕ}

/-- A weight of the monomial `x₀ ^ a x₁ ^ b` is `a` times that of `x₀` plus `b` times that of
`x₁`. -/
theorem weight_eq (w : WittIndex Unit 2 → ℕ) (α : WittIndex Unit 2 →₀ ℕ) :
    α.weight w = α ⟨(), 0⟩ * w ⟨(), 0⟩ + α ⟨(), 1⟩ * w ⟨(), 1⟩ := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [Fintype.sum_sigma]

/-- The monomial `x₀ ^ a x₁ ^ b` has the weight `a + b p`. -/
theorem monomialWeight_eq (α : WittIndex Unit 2 →₀ ℕ) :
    monomialWeight p α = α ⟨(), 0⟩ + α ⟨(), 1⟩ * p := by
  simp [weight_eq, coordWeight]

/-- The monomial `x₀ ^ a x₁ ^ b` has the level `b p`. -/
theorem levelWeight_eq (α : WittIndex Unit 2 →₀ ℕ) :
    α.weight (levelWeight p 2) = α ⟨(), 1⟩ * p := by
  simp [weight_eq, levelWeight]

variable {ι : Type*} {n : ℕ}

/-- For the weights `p ^ j (1 + j)` of the coordinates, the weight of a monomial is the sum of its
total weight and its level. -/
theorem weight_add_levelWeight (α : WittIndex ι n →₀ ℕ) :
    α.weight (coordWeight p n (1 : ι → ℕ) + levelWeight p n) =
      monomialWeight p α + α.weight (levelWeight p n) := by
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.sum_add_distrib, mul_add]

variable [Fact p.Prime] {K : Type*} [CommRing K]

/-- **Translations do not raise the sum of the weight and the level.** Give the coordinate `j` the
weight `p ^ j (1 + j)`, the sum of its total weight `p ^ j` and its level `j p ^ j`. If `F` has
weight at most `s`, then so has each translate `F(y + x)` by Witt vectors `y` over `K`. The proof
is that of `pullback_mem_weightLE_levelWeight`: the generic vector `x` has its coordinate `j` of
weight `p ^ j (1 + j)` (`IsIsobaricWithPole` with weight one and cost one), a constant has weight
zero, and sums keep the property. -/
theorem translate_mem_weightLE_add_levelWeight (y : ι → WittVector p K) {F : JetRing K ι n}
    {s : ℕ} (hF : F ∈ weightLE K (coordWeight p n (1 : ι → ℕ) + levelWeight p n) s) :
    translate n y F ∈ weightLE K (coordWeight p n (1 : ι → ℕ) + levelWeight p n) s := by
  let w : WittIndex ι n → ℕ := coordWeight p n (1 : ι → ℕ) + levelWeight p n
  let 𝒜 := weightLE K w
  have mono : Monotone 𝒜 := weightLE_mono
  have generic (l) : (genericWittPoint p K n l).IsIsobaricWithPole 𝒜 n 1 1 := fun j hj ↦ by
    simpa [genericWittPoint, hj, w, coordWeight, levelWeight, mul_add, mul_comm] using
      X_mem_weightLE (R := K) (w := w) ⟨l, j, hj⟩
  have const (l) : (WittVector.map C (y l)).IsIsobaricWithPole 𝒜 n 1 1 := by
    simpa using ((IsIsobaricBelow.const (𝒜 := 𝒜) (n := n) (y l)).mono mono zero_le_one).withPole
      mono zero_le_one
  rw [translate_eq_eval]
  exact eval_mem_of_isIsobaricWithPole mono (fun l ↦ (const l).add mono zero_le_one (generic l))
    fun α hα ↦ by simpa [weight_add_levelWeight] using hF hα

end Weight

/-! ### The count -/

section Form

open MvPolynomial WittJet

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

open Finset in
/-- List the monomials `x₀ ^ a x₁ ^ b` by the pairs `(b, a)`: those with `b < B` and `a < cap b`
number `∑ b < B, cap b`. -/
theorem encard_exponent_lt (B : ℕ) (cap : ℕ → ℕ) :
    {α : WittIndex Unit 2 →₀ ℕ | α ⟨(), 1⟩ < B ∧ α ⟨(), 0⟩ < cap (α ⟨(), 1⟩)}.encard =
      (∑ b ∈ range B, cap b : ℕ) := by
  let pairs := (range B).sigma fun b ↦ range (cap b)
  let exponent (a : Σ _ : ℕ, ℕ) : WittIndex Unit 2 →₀ ℕ :=
    .single ⟨(), 0⟩ a.2 + .single ⟨(), 1⟩ a.1
  have bijective : exponent.Bijective := Function.bijective_iff_has_inverse.2
    ⟨fun α ↦ ⟨α ⟨(), 1⟩, α ⟨(), 0⟩⟩, fun _ ↦ by simp [exponent],
      fun _ ↦ by simp [exponent, Finsupp.ext_iff, Sigma.forall]⟩
  calc _ = (pairs : Set (Σ _ : ℕ, ℕ)).encard := by
        rw [← Set.encard_preimage_of_bijective bijective]
        congr 1
        ext
        simp [pairs, exponent]
    _ = _ := by simp only [Set.encard_coe_eq_coe_finsetCard, pairs, card_sigma, card_range]

/-- The largest exponent `a` of `x₀` beside `x₁ ^ b` among the unknowns, for `b ≤ 29`: the
monomial `x₀ ^ a x₁ ^ b` has `W = a + b p ≤ 35 p` and `W + L = a + 2 b p ≤ 59 p`. The first bound
is the smaller one for `b ≤ 24`. -/
def cap (p b : ℕ) : ℕ := if b ≤ 24 then (35 - b) * p else (59 - 2 * b) * p

/-- An unknown `x₀ ^ a x₁ ^ b` has `W ≤ 35 p` and `W + L ≤ 59 p`. -/
theorem le_of_le_cap {p a b : ℕ} (hb : b < 30) (ha : a < cap p b + 1) :
    a + b * p ≤ 35 * p ∧ a + b * p + b * p ≤ 59 * p := by
  unfold cap at ha
  interval_cases b <;> norm_num at ha <;> omega

/-- **The auxiliary polynomial.** Give `x₀ ^ a x₁ ^ b` the weight `W = a + b p` and the level
`L = b p`. There is a polynomial `P ≠ 0` in the Witt coordinates `x₀, x₁`, of weight at most
`35 p`, such that for `c = 0, 1` each term of `P(c + x)` has `24 p ≤ W ≤ 35 p` and
`W + L ≤ 59 p`. So `P` vanishes at `0` and at `1` to the order `24 p` in the weight, as `dx ^ 24`
times a polynomial of degree `11` in `x` would. -/
theorem exists_plain [CharP K p] : ∃ P : JetRing K Unit 2, P ≠ 0 ∧
    P ∈ totalWeightLE p K _ (35 * p) ∧ ∀ c : Fin 2,
      ∀ α ∈ (WittJet.translate 2 (fun _ ↦ (c : WittVector p K)) P).support,
        monomialWeight p α ∈ Set.Icc (24 * p) (35 * p) ∧
        monomialWeight p α + α.weight (levelWeight p 2) ≤ 59 * p := by
  -- There are `600 p + 30` unknowns. At each of `0` and `1` forbid the `300 p` monomials with
  -- `W < 24 p`.
  let unknowns : Set (WittIndex Unit 2 →₀ ℕ) :=
    {α | α ⟨(), 1⟩ < 30 ∧ α ⟨(), 0⟩ < cap p (α ⟨(), 1⟩) + 1}
  let below : Set (WittIndex Unit 2 →₀ ℕ) :=
    {α | α ⟨(), 1⟩ < 24 ∧ α ⟨(), 0⟩ < (24 - α ⟨(), 1⟩) * p}
  have card_unknowns : unknowns.encard = (600 * p + 30 : ℕ) := by
    rw [show unknowns.encard = _ from encard_exponent_lt 30 fun b ↦ cap p b + 1, Nat.cast_inj]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, cap]
    norm_num
    ring
  have card_below : below.encard = (300 * p : ℕ) := by
    rw [show below.encard = _ from encard_exponent_lt 24 fun b ↦ (24 - b) * p, Nat.cast_inj]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
    ring
  have fewer : 2 * below.encard < unknowns.encard := by
    rw [card_unknowns, card_below]
    exact mod_cast by omega
  let shift (c : Fin 2) := WittJet.translate (K := K) 2 fun _ : Unit ↦ (c : WittVector p K)
  let condition (c : Fin 2 × below) := lcoeff K c.2.1 ∘ₗ (shift c.1).toLinearMap
  obtain ⟨P, mem, ne_zero, solves⟩ := exists_ne_zero_forall_eq_zero_of_card_lt condition
    (S := unknowns) (by simpa using fewer)
  -- The unknowns have `W ≤ 35 p` and `W + L ≤ 59 p`.
  have bounds {α} (hα : α ∈ P.support) := le_of_le_cap (mem hα).1 (mem hα).2
  have degree : P ∈ totalWeightLE p K _ (35 * p) :=
    mem_weightLE.2 fun α hα ↦ (monomialWeight_eq α).trans_le (bounds hα).1
  have sum : P ∈ weightLE K (coordWeight p 2 (1 : Unit → ℕ) + levelWeight p 2) (59 * p) :=
    mem_weightLE.2 fun α hα ↦ by
      rw [weight_add_levelWeight, monomialWeight_eq, levelWeight_eq]
      exact (bounds hα).2
  refine ⟨P, ne_zero, degree, fun c α hα ↦ ⟨⟨?_, ?_⟩, ?_⟩⟩
  -- A term with `W < 24 p` is among the conditions.
  · by_contra! lt
    rw [monomialWeight_eq] at lt
    have hb : α ⟨(), 1⟩ < 24 := lt_of_mul_lt_mul_right (lt.trans_le' le_add_self) p.zero_le
    have ha : α ⟨(), 0⟩ < (24 - α ⟨(), 1⟩) * p := by
      rw [Nat.sub_mul]
      omega
    exact mem_support_iff.1 hα (solves (c, ⟨α, hb, ha⟩))
  -- A translation raises neither `W` nor `W + L`.
  · exact translate_mem_weightLE bot_le _ degree hα
  · rw [← weight_add_levelWeight]
    exact mem_weightLE.1 (translate_mem_weightLE_add_levelWeight _ sum) α hα

end Form

/-! ### The bound for the height -/

/-- The parameters (`FormBounds`) for the form `dx ^ 24 x ^ 11`: Witt vectors of length
`m + 1 = 2`, and one free number `r`, the bound for the exponents `k` of the charts
`x = c + U ^ k w`. Here `e = 1`: the charts have no denominator for `dU` and `dw`, because the
polynomial of `exists_plain` has terms with more than `24` factors `x₁`. -/
abbrev formBounds (r : ℕ) (pos : 0 < r) : FormBounds where
  m := 1
  D := 24
  j := 11
  r := r
  e := 1
  e_pos := one_pos
  e_le := pos

open MvPolynomial Valuation FormBounds in
/-- For every prime `p` the values of the polynomial of `exists_plain` are **bounded like those of
the form `dx ^ 24 x ^ 11`** in every chart (`ImitatesDifferential`). Under `x = c + U ^ k w` the
coordinate `x₁` has the poles of `dx` (`IsIsobaricWithPole`). A term of weight `W` and level `L`
has the order `W k` in `U` and `L / p` factors `x₁`; by `exists_plain` this is within the order
`min (24 k) (35 k)` and the `24` poles of the form. Adapted from upstream
`Abc.SlopeTwo.exists_imitatesDifferential`. There `p > r` serves to take roots of `U ^ (i + 1)`
for `i < e = r`; here `i = 0`, and no bound for `p` is needed. -/
theorem exists_imitatesDifferential {r : ℕ} (pos : 0 < r) (p : ℕ) [Fact p.Prime] :
    ∃ P : JetRing 𝔽̄_[p] Unit 2, (formBounds r pos).ImitatesDifferential P := by
  let K := 𝔽̄_[p]
  obtain ⟨P, ne_zero, degree, terms⟩ := exists_plain (p := p) (K := K)
  refine ⟨P, ne_zero, by simpa using degree, fun f S _ _ _ v U a w s hs size ↦ ?_⟩
  -- Put `log |U₀| = s - d`. By `size` the vectors `a`, `U ^ (i + 1)`, `U ^ i b`, `b ^ (i + 1)` have
  -- the size `s`. So `U ^ k w` has the size `σ`, and its derivative a pole of size at most `τ`.
  obtain ⟨d, log_eq⟩ : ∃ d, log (v (U.val.coeff 0)) = s - d := ⟨_, (sub_sub_cancel ..).symm⟩
  have hd : 0 ≤ d := by linarith [(size 1).log_le_of_pow hs]
  -- As `e = 1`, the chart has `i = 0`.
  have not_dvd : ¬ p ∣ f.i + 1 := by simp [(Fact.out : p.Prime).ne_one]
  set k := f.k.val
  let τ := f.i * d + (min |k| 1 : ℤ) * d
  let σ := k * (s - d) + s
  have product : ((U ^ k).val * w).IsIsobaricWithPole (v.ball K) 2 σ τ :=
    isIsobaricWithPole_zpow_mul not_dvd hs log_eq (hu := size 1) hd (ha := size 0) (hub := size 2)
      (hb := size 3) k
  -- Evaluate the translate of `P` at `U ^ k w`, and divide the claim by `U₀ ^ (ν p)`.
  let ν := f.poleExponent 24 11
  let X : ℝ := (formBounds r pos).bound
  suffices value : WittJet.eval K 2 (fun _ ↦ (U ^ k).val * w) (WittJet.translate 2
      (fun _ ↦ (f.c : WittVector p K)) P) ∈ v.ball K (X ^ 2 * s * p - ν * (s - d) * p) by
    simpa [ghostComponent_zpow_mul_mem_ball_iff, log_eq, eval_translate] using value
  -- A term of weight `W` and level `L` has the log size `W σ + L τ`.
  refine eval_mem_of_isIsobaricWithPole ball_mono (fun _ ↦ product) fun α hα ↦ ?_
  set W := monomialWeight p α
  set L := α.weight (levelWeight p 2)
  obtain ⟨⟨lower, upper⟩, sum_le⟩ : (24 * p ≤ W ∧ W ≤ 35 * p) ∧ W + L ≤ 59 * p := terms f.c α hα
  have L_le : L ≤ W := by
    simp only [W, L, monomialWeight_eq, levelWeight_eq]
    omega
  -- The form has `24 μ` poles, where `μ = 1` unless `k = 0`, and the order `o` in `U`.
  let μ : ℤ := min |k| 1
  let o : ℤ := min (24 * k) (35 * k)
  have ν_eq : ν = 24 * μ - o := by
    simp [ν, μ, o, k, Chart.poleExponent, poleOrder]
  have τ_eq : τ = μ * d := by simp [τ, μ]
  -- Its degree in `U` and `w`, after multiplication by `U ^ ν`, is at most `X ^ 2`.
  have degree_le : (W * (k + 1) + p * ν : ℝ) ≤ p * X ^ 2 := by
    grw [show k ≤ r from f.k.2.2, upper, ← (formBounds r pos).poleExponent_add_le f]
    exact le_of_eq (by push_cast; ring)
  -- The poles of the term are paid by its order in `U`: `L μ - W k ≤ p (24 μ - o)`.
  have poles_le : L * μ + p * o ≤ W * k + 24 * p * μ := by
    obtain neg | zero | pos := lt_trichotomy k 0
    · -- Here `o = 35 k`, and `L - 24 p ≤ 35 p - W ≤ (35 p - W) |k|`.
      have μ_eq : μ = 1 := min_eq_right (Int.one_le_abs neg.ne)
      have o_eq : o = 35 * k := min_eq_right (by omega)
      rw [μ_eq, o_eq]
      nlinarith [mul_nonneg (show (0 : ℤ) ≤ 35 * p - W by omega) (show 0 ≤ -1 - k by omega)]
    · simp [μ, o, zero]
    · -- Here `o = 24 k`, and `L - 24 p ≤ W - 24 p ≤ (W - 24 p) k`.
      have μ_eq : μ = 1 := min_eq_right (Int.one_le_abs pos.ne')
      have o_eq : o = 24 * k := min_eq_left (by omega)
      rw [μ_eq, o_eq]
      nlinarith [mul_nonneg (show (0 : ℤ) ≤ W - 24 * p by omega) (show 0 ≤ k - 1 by omega)]
  have key : (L : ℝ) * τ ≤ (W * k + p * ν) * d := by
    have cast : ((L * μ + p * o : ℤ) : ℝ) ≤ ((W * k + 24 * p * μ : ℤ) : ℝ) := Int.cast_le.2 poles_le
    push_cast at cast
    rw [τ_eq, ν_eq]
    push_cast
    linear_combination d * cast
  -- Compare the coefficients of `s`, and those of `d`.
  calc W • σ + L • τ = W * (k + 1) * s - W * k * d + L * τ := by
        simp only [nsmul_eq_mul, σ]
        ring
    _ ≤ X ^ 2 * s * p - ν * (s - d) * p := by linear_combination s * degree_le + key

/-- **The height exceeds the radical by `(11 + (48 · 35 + 2) / r) h / 24`**, cleared of
denominators: `24 r (h - rad) < (11 r + 48 · 35 + 2) h` once `h` is at least the threshold. -/
theorem excess {r : ℕ} (pos : 0 < r) {x : ℚ} (hx₀ : x ≠ 0) (hx₁ : x ≠ 1)
    (large : (formBounds r pos).threshold ℚ ≤ absLogHeight₁ x) :
    (r * 24 : ℝ) * (absLogHeight₁ x - logRadical x) <
      (r * 11 + 48 * (24 + 11) + 2) * absLogHeight₁ x := by
  set h := absLogHeight₁ x
  have h0 : 0 ≤ h := absLogHeight₁_nonneg x
  have supplied : SmallInterpolantsAbove ((formBounds r pos).m + 1) 1 (top ℚ).toSubring :=
    smallInterpolantsAbove_rat
  have delta : placeAverage (differentialOrder (top ℚ).modulusSize) ≤ 0 := by
    simpa [modulusSize_top] using placeAverage_mono (differentialOrder_le (top ℚ).modulusSize)
  have discr : (log (rootDiscr ℚ) + placeAverage (top ℚ).modulusSize) / (formBounds r pos).e ≤
      3 * (absLogHeight₁ x / (formBounds r pos).r) := by
    simp [log_rootDiscr_rat, modulusSize_top]
    positivity
  have lt := FormBounds.mul_absLogHeight₁_lt_mul_logRadical_add_tight
    (fun p _ _ ↦ exists_imitatesDifferential pos p) supplied hx₀ hx₁ large discr
  grw [delta] at lt
  push_cast at lt
  -- Clear the denominator `r` of the rounding error.
  have hr : (0 : ℝ) < r := mod_cast pos
  have cancel : (r : ℝ) * (h / r) = h := mul_div_cancel₀ h hr.ne'
  have lt' : (r : ℝ) * ((24 - 11) * h) <
      r * (24 * logRadical x + (48 * (24 + 11) + 2) * (h / r)) := by
    refine mul_lt_mul_of_pos_left ?_ hr
    linarith
  linear_combination lt' + (48 * (24 + 11) + 2 : ℝ) * cancel

/-- The threshold of `formBounds r` over `ℚ`, with exact rounding: if the parameter bound is at
most `2 ^ n` and `n (2 m + 7)` times the exponent of the Witt vanishing range is at most `2 ^ e`,
then the threshold is at most `2 ^ 2 ^ e`. Here `m = 1`. -/
theorem threshold_le {r : ℕ} (pos : 0 < r) {n e : ℕ}
    (bound_le : 64 * (r + 1 * 1 + (24 + 11)) ≤ 2 ^ n)
    (exponent_le : n * (2 * 1 + 7) *
      (211815584 * ((2 + 3) ^ 2 * (160 * (r * 1)) * (1 + 1))) ≤ 2 ^ e) :
    (formBounds r pos).threshold ℚ ≤ 2 ^ 2 ^ e := by
  set B := formBounds r pos
  have bound_le' : B.bound ≤ 2 ^ n := bound_le
  have factor_le : (B.bound ^ (2 * 1 + 7)) ^
      (211815584 * ((2 + 3) ^ 2 * (160 * (r * 1)) * (1 + 1))) ≤ 2 ^ 2 ^ e :=
    calc _ ≤ ((2 ^ n) ^ (2 * 1 + 7)) ^
          (211815584 * ((2 + 3) ^ 2 * (160 * (r * 1)) * (1 + 1))) := by
          gcongr
      _ = 2 ^ (n * (2 * 1 + 7) *
          (211815584 * ((2 + 3) ^ 2 * (160 * (r * 1)) * (1 + 1)))) := by
          rw [← pow_mul, ← pow_mul, mul_assoc n]
      _ ≤ 2 ^ 2 ^ e := Nat.pow_le_pow_right two_pos exponent_le
  have eq : B.threshold ℚ = (((B.bound ^ (2 * 1 + 7)) ^
      (211815584 * ((2 + 3) ^ 2 * (160 * (r * 1)) * (1 + 1))) : ℕ) : ℝ) := by
    simp [FormBounds.threshold, FormBounds.sizeBound, FormBounds.widthBound, B]
  rw [eq]
  exact_mod_cast factor_le

/-- **The rational `abc` inequality with the factor two from a certificate.** Let the chart cap `r`
satisfy the slope condition `(11 r + 48 · 35 + 2) · 2 ≤ 24 r`, that is, `r ≥ 1682`, and let `n`,
`e` bound the parameter bound and the threshold exponent. Then every `x ≠ 0, 1` in `ℚ` has height
at most `2 rad + 2 ^ 2 ^ e`. -/
theorem sharp_rat_two_of_certificate {r n e : ℕ}
    (slope : (r * 11 + 48 * (24 + 11) + 2) * 2 ≤ r * 24)
    (bound_le : 64 * (r + 1 * 1 + (24 + 11)) ≤ 2 ^ n)
    (exponent_le : n * (2 * 1 + 7) *
      (211815584 * ((2 + 3) ^ 2 * (160 * (r * 1)) * (1 + 1))) ≤ 2 ^ e)
    (x : ℚ) (hx₀ : x ≠ 0) (hx₁ : x ≠ 1) :
    absLogHeight₁ x ≤ 2 * logRadical x + 2 ^ 2 ^ e := by
  have pos : 0 < r := by omega
  have le_T := threshold_le pos bound_le exponent_le
  have le_r : (r * 11 + 48 * (24 + 11) + 2 : ℝ) * (1 * ((0 : ℕ) + 1) + 1) ≤ r * 24 := by
    have : (r * 11 + 48 * (24 + 11) + 2) * (1 * (0 + 1) + 1) ≤ r * 24 := slope
    exact_mod_cast this
  have le : absLogHeight₁ x ≤ (1 + 1 / (((0 : ℕ) : ℝ) + 1)) * logRadical x + 2 ^ 2 ^ e :=
    le_of_mul_sub_le 0 one_pos (logRadical_nonneg x) (by positivity) (by positivity) le_r
      fun large _ ↦ by simpa only [one_mul] using (excess pos hx₀ hx₁ (le_T.trans large)).le
  have two : (1 + 1 / (((0 : ℕ) : ℝ) + 1)) = 2 := by norm_num
  rwa [two] at le

/-- **The rational `abc` inequality with the factor two and the inner exponent `59`**: every
`x ≠ 0, 1` in `ℚ` has height at most `2 rad + 2 ^ 2 ^ 59`. The certificate is `r = 1682`, the least
chart cap that the slope condition allows, with the parameter bound `109952 ≤ 2 ^ 17`. -/
theorem sharp_rat_two (x : ℚ) (hx₀ : x ≠ 0) (hx₁ : x ≠ 1) :
    absLogHeight₁ x ≤ 2 * logRadical x + 2 ^ 2 ^ 59 :=
  sharp_rat_two_of_certificate (r := 1682) (n := 17) (e := 59) (by norm_num) (by norm_num)
    (by norm_num) x hx₀ hx₁

/-- **The certificate of `sharp_rat_two`.** The chart cap `r = 1682` satisfies the slope condition
with equality, and `r = 1681` fails it. The parameter bound is `109952`, between `2 ^ 16` and
`2 ^ 17`. The exponent product is `436079146240512000`, strictly between `2 ^ 58` and `2 ^ 59`, so
`59` is the least inner exponent for `r = 1682` and `n = 17`. -/
theorem certificate :
    (1682 * 11 + 48 * (24 + 11) + 2) * 2 = 1682 * 24 ∧
    1681 * 24 < (1681 * 11 + 48 * (24 + 11) + 2) * 2 ∧
    64 * (1682 + 1 * 1 + (24 + 11)) = 109952 ∧ 2 ^ 16 < 109952 ∧ 109952 ≤ 2 ^ 17 ∧
    17 * (2 * 1 + 7) * (211815584 * ((2 + 3) ^ 2 * (160 * (1682 * 1)) * (1 + 1))) =
      436079146240512000 ∧
    2 ^ 58 < 436079146240512000 ∧ 436079146240512000 ≤ 2 ^ 59 := by
  norm_num

/-- The `abc` inequality in logarithmic form. The reduction from `a + b = c` to the height of
`a / c` is that of `Abc.log_le_of_add_eq`. -/
theorem log_le_of_add_eq {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (coprime : a.Coprime b)
    (add_eq : a + b = c) :
    log c ≤ 2 * log (radical (a * b * c) : ℕ) + 2 ^ 2 ^ 59 := by
  have hc : 0 < c := by omega
  have coprime_sum : a.Coprime c := add_eq ▸ Nat.coprime_self_add_right.2 coprime
  let x : ℚ := (a : ℤ) / (c : ℤ)
  have den_eq : (x.den : ℤ) = c := Rat.den_div_eq_of_coprime (mod_cast hc) coprime_sum
  have hx₀ : x ≠ 0 := by positivity
  have hx₁ : x ≠ 1 := ((div_lt_one (mod_cast hc)).2 (mod_cast by omega)).ne
  have height_le : log c ≤ absLogHeight₁ x := by
    grw [← Rat.cast_id x, absLogHeight₁_ratCast, ← le_max_right, Int.ofNat_inj.1 den_eq]
  have radical_le : logRadical x ≤ log (radical (a * b * c) : ℕ) := by
    refine truncatedCount_le_log_of_p_dvd radical_ne_zero fun v meets =>
      (dvd_radical_iff_of_irreducible v.prime_p (by positivity)).2 ?_
    by_contra not_dvd
    simp only [v.prime_p.dvd_mul, not_or, ← v.valuation_natCast_eq_one_iff] at not_dvd
    have sub_one_eq : x - 1 = -b / c := by simp [x, ← add_eq, field]
    rw [Set.mem_ofPred_eq, sub_one_eq] at meets
    simp [x, not_dvd] at meets
  calc log c ≤ absLogHeight₁ x := height_le
    _ ≤ 2 * logRadical x + 2 ^ 2 ^ 59 := sharp_rat_two x hx₀ hx₁
    _ ≤ 2 * log (radical (a * b * c) : ℕ) + 2 ^ 2 ^ 59 :=
      add_le_add_left (mul_le_mul_of_nonneg_left radical_le zero_le_two) _

/-- **The quadratic `abc` inequality with the inner exponent `59`**: for coprime positive integers
with `a + b = c`, the number `c` is at most `exp (2 ^ 2 ^ 59) rad(a b c) ^ 2`. Upstream has `89`,
`AbcImproved.Rational` has `84` and `AbcImproved.Tuned` has `75` in place of `59`. -/
theorem abc_quadratic {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (coprime : a.Coprime b)
    (add_eq : a + b = c) :
    (c : ℝ) ≤ exp (2 ^ 2 ^ 59) * ((radical (a * b * c) : ℕ) : ℝ) ^ 2 := by
  have hc : (0 : ℝ) < c := mod_cast (by omega : 0 < c)
  rw [← log_le_log_iff hc (by positivity), log_mul (exp_ne_zero _) (by positivity), log_exp,
    log_pow, Nat.cast_ofNat, add_comm]
  exact log_le_of_add_eq ha hb coprime add_eq

/-- `abc_quadratic` is not vacuous: its hypotheses hold for `1 + 8 = 9`, where
`rad (1 · 8 · 9) = 6`. -/
example : ((9 : ℕ) : ℝ) ≤ exp (2 ^ 2 ^ 59) * ((radical (1 * 8 * 9) : ℕ) : ℝ) ^ 2 :=
  abc_quadratic (a := 1) (b := 8) (c := 9) one_pos (by norm_num) (by norm_num) rfl

end PlainCount

end Abc

/-- info: 'Abc.PlainCount.sharp_rat_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Abc.PlainCount.sharp_rat_two

/-- info: 'Abc.PlainCount.abc_quadratic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Abc.PlainCount.abc_quadratic
