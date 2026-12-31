import AbcImproved.Rational

/-!
# AbcImproved.Tuned: certificate-driven constants for the rational `abc` inequality

`AbcImproved.Slope` fixes one parameter choice (`D = 512 (l + 3)`, `j = 2868`, chart cap
`r = 16 D`) and rounds every factor of the threshold up to a power of two, which gives the inner
exponent `⌊23 n / 2⌋ + 84`. Nothing in the argument needs that choice or that rounding. This file
states the same argument for an arbitrary parameter tuple and leaves the arithmetic to a
*certificate*: six closed numerical side conditions.

* `d` is the unit of the two-centre count (`Abc.exists_aux`): `D = 16 d (l + 3)`.
* `u` is the room of that count: `j = u + 8 d + 1`.
* `b` is the chart cap as a multiple of the differential degree: `r = b D`.
* `l` is the logarithm of the last Witt index: `m = 2 ^ l`.
* `n` bounds the parameter bound: `FormBounds.bound ≤ 2 ^ n`.
* `e` is the resulting inner exponent: the height threshold is at most `2 ^ 2 ^ e`.

Two things are sharper than in `AbcImproved.Slope`.

* The slope step. `FormBounds.mul_absLogHeight₁_lt_mul_logRadical_add` has the error `96 D h / r`,
  but its proof only spends `(48 (D + j) + 2) h / r`.
  `FormBounds.mul_absLogHeight₁_lt_mul_logRadical_add_tight` states what the proof gives. The
  proof is the same with one line of arithmetic changed, and `j < D` is no longer a hypothesis.
* The rounding. `threshold_le` bounds the threshold by `2 ^ 2 ^ e` from the exact product
  `n (2 m + 7) · 211815584 · 4000 · r · (m + 1) ≤ 2 ^ e`.

`sharp_rat_of_certificate` is the master statement. `exponent` tabulates certified values for
`n ≤ 12` and falls back to `⌊23 n / 2⌋ + 84` beyond; `abc_explicit_tuned` is the resulting `abc`
inequality and `abc_quadratic` its case `n = 0` with the numerals written out. The count is
`Abc.exists_aux` and the range constant is the `211815584` of `AbcImproved.Range`, both unchanged.
The gain is bookkeeping only, so the bound is still a double tower.

## Scope of the table

*Floor at `n = 0`.* No tuple does better than `75` at `n = 0`. This is a statement about the
certificate system, that is, about natural tuples `(d, u, b, l, n, e)` that satisfy the six side
conditions of `sharp_rat_of_certificate` at `t = 0`; it says nothing about other proofs. The
argument has three steps.

* *Residue classes for the room condition.* Replacing `A` by `A + 63` adds `5136 d + 126` to the
  left side of the room condition and `63 u` to the right side, because `33 d (A + 63) / 63` is
  `33 d A / 63 + 33 d`. So the condition holds for every `A ≥ 512` exactly when
  `5136 d + 126 ≤ 63 u` and it holds for the 63 values `A = 512, …, 574`. In particular
  `63 j ≥ 5640 d + 189`, that is `j > 89.52 d`.
* *The slope condition forces `l ≥ 9`.* It gives `2 j < D = 16 d (l + 3)`, hence
  `235 · 2 < 42 (l + 3)`.
* *Monotone cutoff.* The product is increasing in `r`, `l` and `n`. A tuple with `l ≥ 10`, or with
  `l = 9` and `b d ≥ 13`, has product above `2 ^ 74`; so does every tuple with `d > 96` or
  `b > 256`. The finitely many remaining tuples are enumerated.

`scripts/verify_tuned_certificates.py` carries this out in exact integer arithmetic and also
checks that each entry of the table is the best with `d ≤ 96` and `b ≤ 256`. Independently,
`BareDefinition.S6Parent.TowerObstruction.t0_global_floor_e_ge_75_universal` in
`ahrazzle/definiton` (commit `27406f3`) proves the floor for all natural tuples in Lean without
Mathlib; its hypotheses are the six side conditions above. `endpoint_certificate` below records
the tuple that attains `75` and that its product lies strictly between `2 ^ 74` and `2 ^ 75`
(it is about `3.85 %` above `2 ^ 74`).

*Two slopes.* They are different statements and neither implies the other.

* Upper, proved here: `exponent n ≤ ⌊23 n / 2⌋ + 84` for every `n` (`exponent_le_closed_form`).
  For `n ≥ 13` the table falls back to this closed form, which is `Abc.sharp_rat` of
  `AbcImproved.Slope`; its slope is `23 / 2`.
* Lower, necessary for every certificate: `235 (t + 2) < 42 (l + 3)` and `e ≥ 2 l + 2`, hence
  `235 t + 387 ≤ 21 e`. So no certificate of this system has slope below `235 / 21 ≈ 11.19`
  (`necessary_binary_log_slope_235_over_21_universal` in the module cited above).

The table itself rises by about `11.75` per step for `n ≤ 12`, more than either slope, because
the factors `n` and `r` of the product also grow. Whether certificates reach the lower slope for
large `n` is not settled here.
-/

open WittJet Real Module NumberField WittVanishing OrderWithModulus UniqueFactorizationMonoid

noncomputable section

namespace Abc

namespace FormBounds

section Tight

open WittVanishing.Atlas Size

variable {B : FormBounds} {F : Type} [Field F] [NumberField F] {R : OrderWithModulus F}
  (forms : ∀ (p : ℕ) [Fact p.Prime], B.r < p → ∃ P : JetRing 𝔽̄_[p] Unit (B.m + 1),
    B.ImitatesDifferential P)

include forms in
/-- **The abc inequality from polynomials that imitate `dx ^ D x ^ j`, with the error the proof
spends.** Under the hypotheses of `mul_absLogHeight₁_lt_mul_logRadical_add`, without `j < D`:
`(D - j) h < D (rad + avg δ) + (48 (D + j) + 2) h / r`. The proof is that of
`mul_absLogHeight₁_lt_mul_logRadical_add` in `AbcImproved.OnLine`; there the rounding error
`48 (D + j) ρ` is paid from an excess `96 D ρ`, which leaves `48 (D - j) ρ ≥ 2 ρ` unused. -/
theorem mul_absLogHeight₁_lt_mul_logRadical_add_tight
    (supplied : SmallInterpolantsAbove (B.m + 1) 1 R.toSubring)
    {x : F} (hx₀ : x ≠ 0) (hx₁ : x ≠ 1) (large : B.threshold F ≤ absLogHeight₁ x)
    (discr_le : (log (rootDiscr F) + placeAverage R.modulusSize) / B.e ≤
      3 * (absLogHeight₁ x / B.r)) :
    (B.D - B.j) * absLogHeight₁ x < B.D *
      (logRadical x + placeAverage (differentialOrder R.modulusSize)) +
        (48 * (B.D + B.j) + 2) * (absLogHeight₁ x / B.r) := by
  -- Otherwise the multipliers have the surplus `64 h`, which is at most the height of `x ^ X`.
  set h := absLogHeight₁ x
  set ρ := h / B.r
  set rad := logRadical x + placeAverage (differentialOrder R.modulusSize)
  by_contra! excess : B.D * rad + (48 * (B.D + B.j) + 2) * ρ ≤ (B.D - B.j) * h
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
  -- The excess `(48 (D + j) + 2) ρ` pays for the rounding error `48 (D + j) ρ` and leaves `2 ρ`.
  have mean_le := calc placeAverage (fun v ↦ (f v).poleExponent B.D B.j * (f v).order u v)
    _ ≤ B.D * rad - (B.D - B.j) * h + 6 * (B.D + B.j) * (8 * ρ) := by grw [cost_le, error_le]
    _ ≤ -(2 * ρ) := by linarith [excess]
  -- As `X ≥ 64 r`, the multipliers have the surplus `64 h`. So `X h < 64 h`, but `X ≥ 64`.
  have gain : 64 * h ≤ B.bound * ρ := by grw [← r_le, mul_assoc, h_eq]
  have gains : (B.atlas (𝓞 F)).HasLargeMultipliers R (64 * h) (64 * h) (point x y u) :=
    hasLargeMultipliers valid height_le (by linear_combination (B.bound : ℝ) * mean_le + 2 * gain)
  have lt : B.bound * h < 64 * h :=
    mul_absLogHeight₁_lt forms supplied (by linarith) (by linarith) gains
  exact lt.not_ge (mul_le_mul_of_nonneg_right (mod_cast B.le_bound) h_nonneg)

end Tight

end FormBounds

namespace Tuned

variable {d u b l : ℕ}

/-- The form bounds of the parameter tuple `(d, u, b, l)` over `ℚ` (`e = 1`). -/
abbrev formBounds (d u b l : ℕ) (pos : 0 < b * (16 * d * (l + 3))) : FormBounds where
  m := 2 ^ l
  D := 16 * d * (l + 3)
  j := u + 8 * d + 1
  r := b * (16 * d * (l + 3))
  e := 1
  e_pos := one_pos
  e_le := pos

open MvPolynomial Valuation FormBounds in
/-- The auxiliary polynomial of `Abc.exists_aux` imitates `dx ^ D x ^ j` in every chart, for any
count unit `d` whose room condition holds. Adapted from `Abc.SlopeOne.exists_imitatesDifferential`
in `AbcImproved.Slope`. -/
theorem exists_imitatesDifferential (hd : 0 < d) (hr : 512 ≤ b * (16 * d * (l + 3)))
    (room : ∀ A : ℕ, 512 ≤ A →
      (48 * d + 2) * A + 2 + 64 * (33 * d * A / 63 + 1) ≤ u * A)
    (p : ℕ) [Fact p.Prime] (hp : (formBounds d u b l (by omega)).r < p) :
    ∃ P : JetRing 𝔽̄_[p] Unit _, (formBounds d u b l (by omega)).ImitatesDifferential P := by
  set B := formBounds d u b l (by omega)
  let K := 𝔽̄_[p]
  have big : 512 ≤ p ^ B.m := by
    have hp' : b * (16 * d * (l + 3)) < p := hp
    exact (show 512 ≤ p by omega).trans (Nat.le_self_pow (by change 2 ^ l ≠ 0; positivity) p)
  obtain ⟨P, ne, hP⟩ := exists_aux (p := p) (K := K) (m := B.m) (l := l) (D := B.D)
    (M := B.D + B.j) (d := d) (u := u) rfl hd big rfl
    (by change 16 * d * (l + 3) + u + 8 * d < 16 * d * (l + 3) + (u + 8 * d + 1); omega) room
  -- The translates `Q c = P(c + x)` have degree at most `D + j`, and `Q 0 = P`.
  let Q (c : Fin 2) := WittJet.translate _ (fun _ ↦ (c.val : WittVector p K)) P
  have degree (c) : Q c ∈ totalWeightLE p K _ ((B.D + B.j) * p ^ B.m) := by
    simpa using mem_totalWeightLE_of_multidegree_le (hP c).degree_le
  have Q_zero : Q 0 = P := by simp [Q, ← Pi.zero_def]
  refine ⟨P, ne, by simpa [Q_zero] using degree 0,
    fun f S _ _ _ v U a w s hs size ↦ ?_⟩
  -- As `e = 1`, the chart has `i = 0`. So `U` and `w = a + (w - a)` have size `s`.
  have integers : f.localInteger a U.val w = ![a, U.val, w - a, w - a] := by
    simp [Chart.localInteger]
  rw [integers] at size
  have hU : v.WittSizeLE K (B.m + 1) s U.val := size 1
  have hw : v.WittSizeLE K (B.m + 1) s w := by simpa using (size 0).add (size 2)
  -- The denominator `U ^ ν` of the chart clears the pole of the translate `P(c + x)`.
  let k (_ : Unit) : ℤ := f.k
  set ν := f.poleExponent B.D B.j
  have k_le (j) : (k j).natAbs ≤ B.r := by grind only [f.k.2, Set.mem_Icc]
  obtain ⟨R, clears⟩ : HasPoleOrderLE p ν k (Q f.c) := by
    by_cases zero : f.k.val = 0
    · -- The scale does not occur, and `ν = 0`.
      simpa [ν, k, Chart.poleExponent, poleOrder, zero] using! hasPoleOrderLE_zero
    have ν_eq : ν = poleOrder B.D B.D (B.D + B.j) k := by
      simp [ν, k, Chart.poleExponent, Nat.one_le_iff_ne_zero, zero]
    exact ν_eq ▸ (hP f.c).pole k fun j ↦ (k_le j).trans_lt hp
  -- The product `U₀ ^ (ν p ^ m) P(c + U ^ k w)` is the value of the polynomial `R` at
  -- `z = (U, w)`.
  let z (o : Option Unit) := o.elim U.val fun _ ↦ w
  have value_eq : WittVector.ghostComponent B.m (U ^ ν).val *
      WittJet.eval K _ (fun _ ↦ Nat.cast f.c + (U ^ f.k.val).val * w) P = WittJet.eval K _ z R := by
    simpa [Q, k, eval_translate] using clears U fun _ ↦ w
  -- The degree of `R` is at most `|ν| + (r + 1) (D + j) ≤ X ^ 2`, and `z` has size `s`.
  have R_mem : R ∈ totalWeightLE p K _ (B.bound ^ 2 * p ^ B.m) :=
    clears.mem_totalWeightLE k_le (degree f.c) (B.natAbs_poleExponent_add_le f)
  have value_mem : WittJet.eval K _ z R ∈ v.ball K ((B.bound ^ 2 * p ^ B.m) • s) :=
    eval_mem_nsmul_of_mem_totalWeightLE ball_mono hs (Option.rec hU fun _ ↦ hw) R_mem
  rw [value_eq]
  simpa [mul_right_comm] using value_mem

/-- **The height exceeds the radical by `(j + (48 (D + j) + 2) / r) h / D`**, cleared of
denominators: `b D ^ 2 (h - rad) < (b D j + 48 (D + j) + 2) h` once `h` is at least the
threshold. -/
theorem excess (hd : 0 < d) (hr : 512 ≤ b * (16 * d * (l + 3)))
    (room : ∀ A : ℕ, 512 ≤ A →
      (48 * d + 2) * A + 2 + 64 * (33 * d * A / 63 + 1) ≤ u * A)
    {x : ℚ} (hx₀ : x ≠ 0) (hx₁ : x ≠ 1)
    (large : (formBounds d u b l (by omega)).threshold ℚ ≤ absLogHeight₁ x) :
    (b * (16 * d * (l + 3)) * (16 * d * (l + 3)) : ℝ) * (absLogHeight₁ x - logRadical x) <
      (b * (16 * d * (l + 3)) * (u + 8 * d + 1) +
        48 * (16 * d * (l + 3) + (u + 8 * d + 1)) + 2) * absLogHeight₁ x := by
  set h := absLogHeight₁ x
  have h0 : 0 ≤ h := absLogHeight₁_nonneg x
  have supplied : SmallInterpolantsAbove ((formBounds d u b l (by omega)).m + 1) 1
      (top ℚ).toSubring := smallInterpolantsAbove_rat
  have delta : placeAverage (differentialOrder (top ℚ).modulusSize) ≤ 0 := by
    simpa [modulusSize_top] using placeAverage_mono (differentialOrder_le (top ℚ).modulusSize)
  have discr : (log (rootDiscr ℚ) + placeAverage (top ℚ).modulusSize) /
      (formBounds d u b l (by omega)).e ≤
        3 * (absLogHeight₁ x / (formBounds d u b l (by omega)).r) := by
    simp [log_rootDiscr_rat, modulusSize_top]
    positivity
  have lt := FormBounds.mul_absLogHeight₁_lt_mul_logRadical_add_tight
    (exists_imitatesDifferential hd hr room) supplied hx₀ hx₁ large discr
  grw [delta] at lt
  push_cast at lt
  have hb : (0 : ℝ) < b := by
    have : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; omega)
    exact_mod_cast this
  have hd' : (0 : ℝ) < d := mod_cast hd
  have hr' : (0 : ℝ) < b * (16 * d * (l + 3)) := by positivity
  -- Clear the denominator `r = b D` of the rounding error.
  have cancel : (b * (16 * d * (l + 3)) : ℝ) * (h / (b * (16 * d * (l + 3)))) = h :=
    mul_div_cancel₀ h hr'.ne'
  have lt' : (b * (16 * d * (l + 3)) : ℝ) * ((16 * d * (l + 3) - (u + 8 * d + 1)) * h) <
      b * (16 * d * (l + 3)) * (16 * d * (l + 3) * logRadical x +
        (48 * (16 * d * (l + 3) + (u + 8 * d + 1)) + 2) * (h / (b * (16 * d * (l + 3))))) := by
    refine mul_lt_mul_of_pos_left ?_ hr'
    linarith
  linear_combination lt' + (48 * (16 * d * (l + 3) + (u + 8 * d + 1)) + 2 : ℝ) * cancel

/-- The threshold of `formBounds d u b l` over `ℚ`, with exact rounding: if the parameter bound is
at most `2 ^ n` and `n (2 m + 7)` times the exponent of the Witt vanishing range is at most
`2 ^ e`, then the threshold is at most `2 ^ 2 ^ e`. -/
theorem threshold_le (pos : 0 < b * (16 * d * (l + 3))) {n e : ℕ}
    (bound_le : 64 * (b * (16 * d * (l + 3)) + 2 ^ l + (16 * d * (l + 3) + (u + 8 * d + 1))) ≤
      2 ^ n)
    (exponent_le : n * (2 * 2 ^ l + 7) *
      (211815584 * ((2 + 3) ^ 2 * (160 * (b * (16 * d * (l + 3)))) * (2 ^ l + 1))) ≤ 2 ^ e) :
    (formBounds d u b l pos).threshold ℚ ≤ 2 ^ 2 ^ e := by
  set B := formBounds d u b l pos
  have bound_le' : B.bound ≤ 2 ^ n := by
    change 64 * (b * (16 * d * (l + 3)) + 2 ^ l * 1 + (16 * d * (l + 3) + (u + 8 * d + 1))) ≤ _
    rwa [mul_one]
  have factor_le : (B.bound ^ (2 * 2 ^ l + 7)) ^
      (211815584 * ((2 + 3) ^ 2 * (160 * (b * (16 * d * (l + 3)))) * (2 ^ l + 1))) ≤ 2 ^ 2 ^ e :=
    calc _ ≤ ((2 ^ n) ^ (2 * 2 ^ l + 7)) ^
          (211815584 * ((2 + 3) ^ 2 * (160 * (b * (16 * d * (l + 3)))) * (2 ^ l + 1))) := by
          gcongr
      _ = 2 ^ (n * (2 * 2 ^ l + 7) *
          (211815584 * ((2 + 3) ^ 2 * (160 * (b * (16 * d * (l + 3)))) * (2 ^ l + 1)))) := by
          rw [← pow_mul, ← pow_mul, mul_assoc n]
      _ ≤ 2 ^ 2 ^ e := Nat.pow_le_pow_right two_pos exponent_le
  have eq : B.threshold ℚ = (((B.bound ^ (2 * 2 ^ l + 7)) ^
      (211815584 * ((2 + 3) ^ 2 * (160 * (b * (16 * d * (l + 3)))) * (2 ^ l + 1))) : ℕ) : ℝ) := by
    simp [FormBounds.threshold, FormBounds.sizeBound, FormBounds.widthBound, B]
  rw [eq]
  exact_mod_cast factor_le

/-- **The rational `abc` inequality from a certificate.** Let `(d, u, b, l)` satisfy the room
condition of the two-centre count and the slope condition
`(b D j + 48 (D + j) + 2) (t + 2) ≤ b D ^ 2`, where `D = 16 d (l + 3)` and `j = u + 8 d + 1`, and
let `n`, `e` bound the parameter bound and the threshold exponent. Then every `x ≠ 0, 1` in `ℚ`
has height at most `(1 + 1 / (t + 1)) rad + 2 ^ 2 ^ e`. -/
theorem sharp_rat_of_certificate (t : ℕ) {n e : ℕ} (hd : 0 < d)
    (hr : 512 ≤ b * (16 * d * (l + 3)))
    (room : ∀ A : ℕ, 512 ≤ A →
      (48 * d + 2) * A + 2 + 64 * (33 * d * A / 63 + 1) ≤ u * A)
    (slope : (b * (16 * d * (l + 3)) * (u + 8 * d + 1) +
      48 * (16 * d * (l + 3) + (u + 8 * d + 1)) + 2) * (t + 2) ≤
        b * (16 * d * (l + 3)) * (16 * d * (l + 3)))
    (bound_le : 64 * (b * (16 * d * (l + 3)) + 2 ^ l + (16 * d * (l + 3) + (u + 8 * d + 1))) ≤
      2 ^ n)
    (exponent_le : n * (2 * 2 ^ l + 7) *
      (211815584 * ((2 + 3) ^ 2 * (160 * (b * (16 * d * (l + 3)))) * (2 ^ l + 1))) ≤ 2 ^ e)
    (x : ℚ) (hx₀ : x ≠ 0) (hx₁ : x ≠ 1) :
    absLogHeight₁ x ≤ (1 + 1 / (t + 1)) * logRadical x + 2 ^ 2 ^ e := by
  have le_T := threshold_le (u := u) (show 0 < b * (16 * d * (l + 3)) by omega) bound_le
    exponent_le
  have le_r : ((b * (16 * d * (l + 3)) * (u + 8 * d + 1) +
      48 * (16 * d * (l + 3) + (u + 8 * d + 1)) + 2 : ℝ)) * (1 * (t + 1) + 1) ≤
        b * (16 * d * (l + 3)) * (16 * d * (l + 3)) := by
    have : (b * (16 * d * (l + 3)) * (u + 8 * d + 1) +
        48 * (16 * d * (l + 3) + (u + 8 * d + 1)) + 2) * (1 * (t + 1) + 1) ≤
          b * (16 * d * (l + 3)) * (16 * d * (l + 3)) := by
      rw [one_mul, add_assoc]
      exact slope
    exact_mod_cast this
  exact le_of_mul_sub_le t one_pos (logRadical_nonneg x) (by positivity) (by positivity) le_r
    fun large _ ↦ by
      simpa only [one_mul] using (excess hd hr room hx₀ hx₁ (le_T.trans large)).le

/-! ### The certified table -/

/-- Certified inner exponents: the height threshold for `ε = 1 / (n + 1)` is at most
`2 ^ 2 ^ exponent n`. For `n ≤ 12` the value comes from the best certificate with `d ≤ 96` and
`b ≤ 256` (least admissible `u` and `l` for each pair); beyond the table it is the closed form of
`AbcImproved.Slope`. -/
def exponent : ℕ → ℕ
  | 0 => 75
  | 1 => 87
  | 2 => 99
  | 3 => 111
  | 4 => 123
  | 5 => 135
  | 6 => 147
  | 7 => 158
  | 8 => 170
  | 9 => 182
  | 10 => 193
  | 11 => 205
  | 12 => 216
  | n + 13 => 23 * (n + 13) / 2 + 84

/-- The table is never worse than the closed form `⌊23 n / 2⌋ + 84`. -/
theorem exponent_le_closed_form (n : ℕ) : exponent n ≤ 23 * n / 2 + 84 := by
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => decide
  | _ + 13 => exact le_rfl

/-- On the table it is strictly better, by between `5` and `9`. -/
theorem exponent_add_five_le {n : ℕ} (hn : n ≤ 12) : exponent n + 5 ≤ 23 * n / 2 + 84 := by
  interval_cases n <;> decide

/-- **The rational `abc` inequality with the tabulated constants.** -/
theorem sharp_rat (t : ℕ) (x : ℚ) (hx₀ : x ≠ 0) (hx₁ : x ≠ 1) :
    absLogHeight₁ x ≤ (1 + 1 / (t + 1)) * logRadical x + 2 ^ 2 ^ exponent t := by
  match t with
  | 0 =>
    exact sharp_rat_of_certificate 0 (d := 12) (u := 981) (b := 1) (l := 9) (n := 19) (e := 75)
      (by norm_num) (by norm_num) (by intro A h; omega) (by norm_num) (by norm_num)
      (by norm_num) x hx₀ hx₁
  | 1 =>
    exact sharp_rat_of_certificate 1 (d := 11) (u := 899) (b := 1) (l := 15) (n := 22) (e := 87)
      (by norm_num) (by norm_num) (by intro A h; omega) (by norm_num) (by norm_num)
      (by norm_num) x hx₀ hx₁
  | 2 =>
    exact sharp_rat_of_certificate 2 (d := 26) (u := 2122) (b := 1) (l := 20) (n := 27) (e := 99)
      (by norm_num) (by norm_num) (by intro A h; omega) (by norm_num) (by norm_num)
      (by norm_num) x hx₀ hx₁
  | 3 =>
    exact sharp_rat_of_certificate 3 (d := 19) (u := 1552) (b := 1) (l := 26) (n := 33) (e := 111)
      (by norm_num) (by norm_num) (by intro A h; omega) (by norm_num) (by norm_num)
      (by norm_num) x hx₀ hx₁
  | 4 =>
    exact sharp_rat_of_certificate 4 (d := 53) (u := 4323) (b := 1) (l := 31) (n := 38) (e := 123)
      (by norm_num) (by norm_num) (by intro A h; omega) (by norm_num) (by norm_num)
      (by norm_num) x hx₀ hx₁
  | 5 =>
    exact sharp_rat_of_certificate 5 (d := 31) (u := 2530) (b := 1) (l := 37) (n := 44) (e := 135)
      (by norm_num) (by norm_num) (by intro A h; omega) (by norm_num) (by norm_num)
      (by norm_num) x hx₀ hx₁
  | 6 =>
    exact sharp_rat_of_certificate 6 (d := 24) (u := 1959) (b := 1) (l := 43) (n := 50) (e := 147)
      (by norm_num) (by norm_num) (by intro A h; omega) (by norm_num) (by norm_num)
      (by norm_num) x hx₀ hx₁
  | 7 =>
    exact sharp_rat_of_certificate 7 (d := 50) (u := 4079) (b := 1) (l := 48) (n := 55) (e := 158)
      (by norm_num) (by norm_num) (by intro A h; omega) (by norm_num) (by norm_num)
      (by norm_num) x hx₀ hx₁
  | 8 =>
    exact sharp_rat_of_certificate 8 (d := 34) (u := 2774) (b := 1) (l := 54) (n := 61) (e := 170)
      (by norm_num) (by norm_num) (by intro A h; omega) (by norm_num) (by norm_num)
      (by norm_num) x hx₀ hx₁
  | 9 =>
    exact sharp_rat_of_certificate 9 (d := 85) (u := 6932) (b := 1) (l := 59) (n := 66) (e := 182)
      (by norm_num) (by norm_num) (by intro A h; omega) (by norm_num) (by norm_num)
      (by norm_num) x hx₀ hx₁
  | 10 =>
    exact sharp_rat_of_certificate 10 (d := 49) (u := 3997) (b := 1) (l := 65) (n := 72) (e := 193)
      (by norm_num) (by norm_num) (by intro A h; omega) (by norm_num) (by norm_num)
      (by norm_num) x hx₀ hx₁
  | 11 =>
    exact sharp_rat_of_certificate 11 (d := 36) (u := 2937) (b := 1) (l := 71) (n := 78) (e := 205)
      (by norm_num) (by norm_num) (by intro A h; omega) (by norm_num) (by norm_num)
      (by norm_num) x hx₀ hx₁
  | 12 =>
    exact sharp_rat_of_certificate 12 (d := 72) (u := 5872) (b := 1) (l := 76) (n := 83) (e := 216)
      (by norm_num) (by norm_num) (by intro A h; omega) (by norm_num) (by norm_num)
      (by norm_num) x hx₀ hx₁
  | t + 13 =>
    exact Abc.sharp_rat (t + 13) x hx₀ hx₁

/-- The `abc` inequality in logarithmic form, with the tabulated constants. The reduction from
`a + b = c` to the height of `a / c` is that of `Abc.log_le_of_add_eq`. -/
theorem log_le_of_add_eq (n : ℕ) {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (coprime : a.Coprime b)
    (add_eq : a + b = c) :
    log c ≤ (1 + 1 / (n + 1)) * log (radical (a * b * c) : ℕ) + 2 ^ 2 ^ exponent n := by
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
  grw [height_le, ← radical_le]
  exact sharp_rat n x hx₀ hx₁

/-- **The `abc` inequality with the tabulated constants**: for coprime positive integers with
`a + b = c`, the number `c` is at most `exp (2 ^ 2 ^ exponent n) rad(a b c) ^ (1 + 1 / (n + 1))`.
For `n = 0` this reads `c ≤ exp (2 ^ 2 ^ 75) rad(a b c) ^ 2`. -/
theorem abc_explicit_tuned (n : ℕ) {a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (coprime : a.Coprime b) (add_eq : a + b = c) :
    c ≤ exp (2 ^ 2 ^ exponent n) * (radical (a * b * c) : ℕ) ^ (1 + 1 / (n + 1) : ℝ) := by
  have hc : (0 : ℝ) < c := mod_cast (by omega : 0 < c)
  rw [← log_le_log_iff hc (by positivity), log_mul (exp_ne_zero _) (by positivity), log_exp,
    log_rpow (by positivity), add_comm]
  exact log_le_of_add_eq n ha hb coprime add_eq

/-- The case `n = 0` with every numeral written out: for coprime positive integers with
`a + b = c`, the number `c` is at most `exp (2 ^ 2 ^ 75) rad(a b c) ^ 2`. Upstream has `89` and
`AbcImproved.Rational` has `84` in place of `75`. -/
theorem abc_quadratic {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (coprime : a.Coprime b)
    (add_eq : a + b = c) :
    (c : ℝ) ≤ exp (2 ^ 2 ^ 75) * ((radical (a * b * c) : ℕ) : ℝ) ^ 2 := by
  have h := abc_explicit_tuned 0 ha hb coprime add_eq
  have two : (1 + 1 / ((0 : ℕ) + 1 : ℝ)) = ((2 : ℕ) : ℝ) := by norm_num
  rw [two, rpow_natCast] at h
  exact h

/-- **The endpoint certificate.** The tuple `(d, u, b, l, n, e) = (12, 981, 1, 9, 19, 75)`
satisfies the six side conditions of `sharp_rat_of_certificate` at `t = 0` together, so the first
row of the table is not vacuous. Its product is `19616883228635332608000`, strictly between
`2 ^ 74` and `2 ^ 75`, so `75` is the least exponent for this tuple. -/
theorem endpoint_certificate :
    0 < 12 ∧ 512 ≤ 1 * (16 * 12 * (9 + 3)) ∧
    (∀ A : ℕ, 512 ≤ A → (48 * 12 + 2) * A + 2 + 64 * (33 * 12 * A / 63 + 1) ≤ 981 * A) ∧
    (1 * (16 * 12 * (9 + 3)) * (981 + 8 * 12 + 1) +
      48 * (16 * 12 * (9 + 3) + (981 + 8 * 12 + 1)) + 2) * (0 + 2) ≤
        1 * (16 * 12 * (9 + 3)) * (16 * 12 * (9 + 3)) ∧
    64 * (1 * (16 * 12 * (9 + 3)) + 2 ^ 9 + (16 * 12 * (9 + 3) + (981 + 8 * 12 + 1))) ≤ 2 ^ 19 ∧
    19 * (2 * 2 ^ 9 + 7) *
      (211815584 * ((2 + 3) ^ 2 * (160 * (1 * (16 * 12 * (9 + 3)))) * (2 ^ 9 + 1))) =
        19616883228635332608000 ∧
    2 ^ 74 < 19616883228635332608000 ∧ 19616883228635332608000 ≤ 2 ^ 75 :=
  ⟨by norm_num, by norm_num, fun A h ↦ by omega, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num⟩

/-- `abc_quadratic` is not vacuous: its hypotheses hold for `1 + 8 = 9`, where
`rad (1 · 8 · 9) = 6`. -/
example : ((9 : ℕ) : ℝ) ≤ exp (2 ^ 2 ^ 75) * ((radical (1 * 8 * 9) : ℕ) : ℝ) ^ 2 :=
  abc_quadratic (a := 1) (b := 8) (c := 9) one_pos (by norm_num) (by norm_num) rfl

end Tuned

end Abc

/-- info: 'Abc.Tuned.abc_explicit_tuned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Abc.Tuned.abc_explicit_tuned

/-- info: 'Abc.Tuned.abc_quadratic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Abc.Tuned.abc_quadratic
