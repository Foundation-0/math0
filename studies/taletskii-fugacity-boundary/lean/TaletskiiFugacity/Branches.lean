import TaletskiiFugacity.Certificates

/-!
# The three regimes

From the defining relation of each regime to `LocalScalars` and `RestoreScalars`.
-/

namespace Taletskii

universe u

open CommRing OrderedField

variable {K : Type u} [OrderedField K] {lam t : K}

/-- Scalar inequalities for restoring vertices of negative cap and degree 0, 1, 2. -/
structure RestoreScalars (lam t : K) : Prop where
  zero : t ^ 3 ≤ 1 + lam
  one : t ^ 2 * (1 + lam) ≤ 1 + 2 * lam
  two : t * (1 + lam) ^ 2 ≤ (1 + lam) ^ 2 + lam

/-- A certificate for `t ≤ 1 + L * Q`, the degree-two restoration when `(1 + lam) * Q = 1`. -/
def sqrtRestoreP : List Int := psub (padd [1] (pmul sqrtL sqrtQ)) [0, 1]
/-- `t ^ 6 * (1 - t) + (t ^ 3 - 1)`. -/
def cubeRestoreP : List Int := padd (pmul (pX 6) [1, -1]) cubeL

theorem sqrt_restore_check : cert sqrtIvl sqrtRestoreP = true := by decide +kernel
theorem cube_restore_check : cert cubeIvl cubeRestoreP = true := by decide +kernel

theorem esum_four_two (lam : K) : esum lam 4 (ind 2) = 1 + 4 * lam + 6 * lam ^ 2 := by
  show (((1 + lam * 1) + lam * (1 + lam * 1)) + lam * ((1 + lam * 1) + lam * (1 + lam * 0)))
    + lam * (((1 + lam * 1) + lam * (1 + lam * 0)) + lam * ((1 + lam * 0) + lam * (0 + lam * 0))) = _
  ring_in [lam]

theorem esum_four_one (lam : K) : esum lam 4 (ind 1) = 1 + 4 * lam := by
  show (((1 + lam * 1) + lam * (1 + lam * 0)) + lam * ((1 + lam * 0) + lam * (0 + lam * 0)))
    + lam * (((1 + lam * 0) + lam * (0 + lam * 0)) + lam * ((0 + lam * 0) + lam * (0 + lam * 0))) = _
  ring_in [lam]

/-- A base whose square or cube exceeds one is at least one. -/
theorem one_le_of_pow (ht : 0 < t) (k : Nat) (h : 1 < t ^ k) : 1 ≤ t := by
  cases le_total 1 t with
  | inl q => exact q
  | inr q =>
    have := pow_le_pow_left (le_of_lt ht) q k
    rw [one_pow] at this
    exact absurd this (not_le_of_lt h)

theorem one_lt_one_add (hl : 0 < lam) : 1 < 1 + lam :=
  lt_of_not_le fun q => not_le_of_lt hl (le_cert q (by ring_in [lam]))

/-! ### Square-root branch -/

theorem sqrt_upper (hl : 0 < lam) (ht : 0 < t) (h : t ^ 2 * (1 + lam) = 1 + 2 * lam)
    (hc : 6 * lam ^ 3 ≤ 5 * lam + 2) : ofNat 100000 * t ≤ ofNat 123163 := by
  cases le_total (ofNat 100000 * t) (ofNat 123163) with
  | inl q => exact q
  | inr q =>
    exfalso
    have h1 : (ofNat 123163 : K) * ofNat 123163 ≤ (ofNat 100000 * t) * (ofNat 100000 * t) :=
      mul_le_mul q q (ofNat_nonneg _) (mul_nn (ofNat_nonneg _) (le_of_lt ht))
    have h2 := mul_le_left (add_nn zero_le_one (le_of_lt hl)) h1
    have h3 : (ofNat 5169124569 : K) ≤ ofNat 4830875431 * lam := by
      have e : (1 + lam) * (ofNat 100000 * t * (ofNat 100000 * t)) =
          ofNat 10000000000 * (t ^ 2 * (1 + lam)) := by ring_in [lam, t]
      rw [e, h] at h2
      exact le_cert h2 (by ring_in [lam])
    have h4 : (ofNat 107001 : K) ≤ ofNat 100000 * lam := by
      refine le_of_mul_le_mul_left (ofNat_pos (K := K) (n := 4830875431) (by decide)) ?_
      have h5 := mul_le_left (ofNat_nonneg (K := K) 100000) h3
      exact le_cert (add_le_add h5 (ofNat_nonneg (K := K) 3954907569)) (by ring_in [lam])
    have hu := sub_nonneg h4
    generalize hU : ofNat 100000 * lam - ofNat 107001 = U at hu
    have h6 : (ofNat 1000000000000000 : K) * (5 * lam + 2 - 6 * lam ^ 3) =
        -(6 * U ^ 3 + 1926018 * U ^ 2 + 156085852018 * U + ofNat 414083926006) + ofNat 0 := by
      rw [← hU]; ring_in [lam]
    have h7 := mul_nn (ofNat_nonneg (K := K) 1000000000000000) (sub_nonneg hc)
    rw [h6] at h7
    have h8 : 0 ≤ 6 * U ^ 3 + 1926018 * U ^ 2 + 156085852018 * U :=
      add_nn (add_nn (mul_nn (ofNat_nonneg 6) (pow_nonneg hu 3))
        (mul_nn (ofNat_nonneg 1926018) (pow_nonneg hu 2))) (mul_nn (ofNat_nonneg 156085852018) hu)
    refine not_le_of_lt (ofNat_pos (K := K) (n := 414083926006) (by decide)) ?_
    exact le_cert (add_le_add h7 h8) (by ring_in [U])

theorem eval_sqrtQ (t : K) : evalPoly sqrtQ t = 2 - t ^ 2 := by
  show ofInt 2 + t * (ofInt 0 + t * (ofInt (-1) + t * 0)) = _
  ring_in [t]
theorem eval_sqrtL (t : K) : evalPoly sqrtL t = t ^ 2 - 1 := by
  show ofInt (-1) + t * (ofInt 0 + t * (ofInt 1 + t * 0)) = _
  ring_in [t]
theorem eval_cubeL (t : K) : evalPoly cubeL t = t ^ 3 - 1 := by
  show ofInt (-1) + t * (ofInt 0 + t * (ofInt 0 + t * (ofInt 1 + t * 0))) = _
  ring_in [t]

theorem ofNat_one_mul (x : K) : ofNat 1 * x = x := one_mul x

theorem sqrt_point (hl : 0 < lam) (ht : 0 < t) (h : t ^ 2 * (1 + lam) = 1 + 2 * lam)
    (hc : 6 * lam ^ 3 ≤ 5 * lam + 2) : Point sqrtIvl sqrtL sqrtQ lam t := by
  have hm := one_lt_one_add hl
  have hm0 := lt_of_lt_of_le zero_lt_one (le_of_lt hm)
  have hprod : (1 + lam) * (2 - t ^ 2) = 1 := by
    have e : (1 + lam) * (2 - t ^ 2) = 2 + 2 * lam - t ^ 2 * (1 + lam) := by ring_in [lam, t]
    rw [e, h]; ring_in [lam]
  have hQ : 0 < 2 - t ^ 2 := by
    refine lt_of_not_le fun q => not_le_of_lt (zero_lt_one (K := K)) ?_
    have := mul_le_left (le_of_lt hm0) q
    rwa [hprod, mul_zero] at this
  have hrel : t ^ 2 - 1 = (2 - t ^ 2) * lam := by
    have e : t ^ 2 - 1 - (2 - t ^ 2) * lam = t ^ 2 * (1 + lam) - (1 + 2 * lam) := by
      ring_in [lam, t]
    apply eq_of_sub_eq_zero
    rw [e, h, sub_self]
  have h1 : 1 ≤ t := by
    refine one_le_of_pow ht 2 (lt_of_not_le fun q => ?_)
    have h2 := mul_pos hQ hl
    rw [← hrel] at h2
    exact not_le_of_lt h2 (le_cert q (by ring_in [t]))
  refine point_of_mem (Nat.succ_pos _) (by decide) ?_ (sqrt_upper hl ht h hc) ?_ ?_ hl h1
  · show ofNat 1 ≤ ofNat 1 * t
    rw [ofNat_one_mul]; exact h1
  · rw [eval_sqrtQ]; exact hQ
  · rw [eval_sqrtL, eval_sqrtQ]; exact hrel

/-- Under the critical cubic, the four-clique inequality holds on the square-root branch. -/
theorem sqrt_clique_four (hl : 0 < lam) (h : t ^ 2 * (1 + lam) = 1 + 2 * lam)
    (hc : 6 * lam ^ 3 ≤ 5 * lam + 2) :
    esum lam 4 (ind 2) ≤ t ^ 4 * esum lam 4 (ind 1) := by
  rw [esum_four_two, esum_four_one]
  have hm0 := lt_of_lt_of_le zero_lt_one (le_of_lt (one_lt_one_add hl))
  refine le_of_mul_le_mul_left (mul_pos hm0 hm0) ?_
  have e : (1 + lam) * (1 + lam) * (t ^ 4 * (1 + 4 * lam)) =
      (t ^ 2 * (1 + lam)) * (t ^ 2 * (1 + lam)) * (1 + 4 * lam) := by ring_in [lam, t]
  rw [e, h]
  exact le_cert (mul_le_left (le_of_lt hl) hc) (by ring_in [lam])

/-- All local inequalities on the square-root branch, up to the critical cubic. -/
theorem localScalars_sqrt (hl : 0 < lam) (ht : 0 < t) (h : t ^ 2 * (1 + lam) = 1 + 2 * lam)
    (hc : 6 * lam ^ 3 ≤ 5 * lam + 2) : LocalScalars lam t :=
  localScalars_of_checkAll (sqrt_point hl ht h hc) sqrt_checks (sqrt_clique_four hl h hc)

theorem restoreScalars_sqrt (hl : 0 < lam) (ht : 0 < t) (h : t ^ 2 * (1 + lam) = 1 + 2 * lam)
    (h3 : t ^ 3 ≤ 1 + lam) (hc : 6 * lam ^ 3 ≤ 5 * lam + 2) : RestoreScalars lam t := by
  refine ⟨h3, le_of_eq h, ?_⟩
  have P := sqrt_point hl ht h hc
  have h1 := P.pos _ sqrt_restore_check
  have hrel := P.hl
  rw [sqrtRestoreP, eval_psub, eval_padd, eval_pmul, eval_one, eval_sqrtL, eval_sqrtQ] at h1
  have hx : evalPoly [0, 1] t = t := by
    show ofInt 0 + t * (ofInt 1 + t * 0) = _; ring_in [t]
  rw [hx] at h1
  have hm0 := add_nn zero_le_one (le_of_lt hl)
  refine le_cert (mul_le_left (mul_nn hm0 hm0) h1) ?_
  have hprod : (1 + lam) * (2 - t ^ 2) = 1 := by
    have e : (1 + lam) * (2 - t ^ 2) = 2 + 2 * lam - t ^ 2 * (1 + lam) := by ring_in [lam, t]
    rw [e, h]; ring_in [lam]
  have hL : (1 + lam) * (t ^ 2 - 1) = lam := by
    have e : (1 + lam) * (t ^ 2 - 1) = t ^ 2 * (1 + lam) - 1 - lam := by ring_in [lam, t]
    rw [e, h]; ring_in [lam]
  have e : (1 + lam) * (1 + lam) * (1 + (t ^ 2 - 1) * (2 - t ^ 2) - t) =
      (1 + lam) * (1 + lam) * (1 - t) + ((1 + lam) * (t ^ 2 - 1)) * ((1 + lam) * (2 - t ^ 2)) := by
    ring_in [lam, t]
  rw [e, hprod, hL]
  ring_in [lam, t]

/-! ### Cube-root branch -/

theorem cube_upper (h : t ^ 3 = 1 + lam) (h2 : t ^ 2 * (1 + lam) ≤ 1 + 2 * lam) :
    ofNat 5 * t ≤ ofNat 6 := by
  cases le_total (ofNat 5 * t) (ofNat 6) with
  | inl q => exact q
  | inr q =>
    exfalso
    have e : lam = t ^ 3 - 1 := by rw [h]; ring_in [lam]
    rw [e] at h2
    have hu := sub_nonneg q
    generalize hU : ofNat 5 * t - ofNat 6 = U at hu
    have h3 := mul_le_left (ofNat_nonneg (K := K) 3125) h2
    have h4 : 0 ≤ U ^ 5 + 30 * U ^ 4 + 310 * U ^ 3 + 1260 * U ^ 2 + 1080 * U :=
      add_nn (add_nn (add_nn (add_nn (pow_nonneg hu 5) (mul_nn (ofNat_nonneg 30) (pow_nonneg hu 4)))
        (mul_nn (ofNat_nonneg 310) (pow_nonneg hu 3)))
        (mul_nn (ofNat_nonneg 1260) (pow_nonneg hu 2))) (mul_nn (ofNat_nonneg 1080) hu)
    refine not_le_of_lt (ofNat_pos (K := K) (n := 101) (by decide)) ?_
    exact le_cert (add_le_add h3 h4) (by rw [← hU]; ring_in [t])

theorem cube_one_le (hl : 0 < lam) (ht : 0 < t) (h : t ^ 3 = 1 + lam) : 1 ≤ t :=
  one_le_of_pow ht 3 (by rw [h]; exact one_lt_one_add hl)

theorem eval_oneP_pos (t : K) : 0 < evalPoly oneP t := by
  rw [oneP, eval_one]; exact zero_lt_one

theorem cube_rel (h : t ^ 3 = 1 + lam) : evalPoly cubeL t = evalPoly oneP t * lam := by
  rw [eval_cubeL, oneP, eval_one, h]; ring_in [lam]

/-- All local inequalities on the cube-root branch. The two sub-intervals meet at `11 / 10`,
where the row `(2, 5, 0)` changes from (2') to (3). -/
theorem localScalars_cube (hl : 0 < lam) (ht : 0 < t) (h : t ^ 3 = 1 + lam)
    (h2 : t ^ 2 * (1 + lam) ≤ 1 + 2 * lam) : LocalScalars lam t := by
  have h1 := cube_one_le hl ht h
  have hu := cube_upper h h2
  have h1' : ofNat 1 ≤ ofNat 1 * t := by rw [ofNat_one_mul]; exact h1
  have Pw : Point cubeIvl cubeL oneP lam t := point_of_mem (Nat.succ_pos _) (Nat.succ_pos _)
    h1' hu (eval_oneP_pos t) (cube_rel h) hl h1
  have h4 := clique_sound Pw cube_clique_four
  cases le_total (ofNat 10 * t) (ofNat 11) with
  | inl q => exact localScalars_of_checkAll (J := cubeIvlA) (point_of_mem (Nat.succ_pos _)
      (Nat.succ_pos _) h1' q (eval_oneP_pos t) (cube_rel h) hl h1) cube_checks_low h4
  | inr q => exact localScalars_of_checkAll (J := cubeIvlB) (point_of_mem (Nat.succ_pos _)
      (Nat.succ_pos _) q hu (eval_oneP_pos t) (cube_rel h) hl h1) cube_checks_high h4

theorem restoreScalars_cube (hl : 0 < lam) (ht : 0 < t) (h : t ^ 3 = 1 + lam)
    (h2 : t ^ 2 * (1 + lam) ≤ 1 + 2 * lam) : RestoreScalars lam t := by
  refine ⟨le_of_eq h, h2, ?_⟩
  have h1 := cube_one_le hl ht h
  have h1' : ofNat 1 ≤ ofNat 1 * t := by rw [ofNat_one_mul]; exact h1
  have P : Point cubeIvl cubeL oneP lam t := point_of_mem (Nat.succ_pos _) (Nat.succ_pos _)
    h1' (cube_upper h h2) (eval_oneP_pos t) (cube_rel h) hl h1
  have h3 := P.pos _ cube_restore_check
  rw [cubeRestoreP, eval_padd, eval_pmul, eval_pX, eval_cubeL] at h3
  have hx : evalPoly [1, -1] t = 1 - t := by
    show ofInt 1 + t * (ofInt (-1) + t * 0) = _; ring_in [t]
  rw [hx] at h3
  refine le_cert h3 ?_
  rw [← h]
  have e : lam = t ^ 3 - 1 := by rw [h]; ring_in [lam]
  rw [e]
  ring_in [t]

/-- The two branches overlap: at `lam = 91 / 125`, the cube-root endpoint `t = 6 / 5`, the
square-root rate is already the smaller one. In integers, `(1 + lam) ^ 5 > (1 + 2 * lam) ^ 3`. -/
theorem branch_crossover : (125 + 2 * 91) ^ 3 * 125 ^ 2 < (125 + 91) ^ 5 := by decide

/-! ### Unit weight -/

theorem unit_lower (ht : 0 < t) (h : 11 ≤ 5 * t ^ 4) : ofNat 12167 ≤ ofNat 10000 * t := by
  cases le_total (ofNat 12167) (ofNat 10000 * t) with
  | inl q => exact q
  | inr q =>
    exfalso
    have h1 := pow_le_pow_left (mul_nn (ofNat_nonneg _) (le_of_lt ht)) q 4
    have h2 := mul_le_left (ofNat_nonneg (K := K) 10000000000000000) h
    refine not_le_of_lt (ofNat_pos (K := K) (n := 110000000000000000 - 5 * 12167 ^ 4) (by decide)) ?_
    exact le_cert (add_le_add (mul_le_left (ofNat_nonneg 5) h1) h2) (by ring_in [t])

theorem unit_upper (h : 2 * t ^ 2 ≤ 3) : ofNat 1000 * t ≤ ofNat 1225 := by
  cases le_total (ofNat 1000 * t) (ofNat 1225) with
  | inl q => exact q
  | inr q =>
    exfalso
    have h1 := pow_le_pow_left (ofNat_nonneg _) q 2
    have h2 := mul_le_left (ofNat_nonneg (K := K) 1000000) h
    refine not_le_of_lt (ofNat_pos (K := K) (n := 1250) (by decide)) ?_
    exact le_cert (add_le_add (mul_le_left (ofNat_nonneg 2) h1) h2) (by ring_in [t])

/-- All local inequalities at unit weight, with no root assumed to exist. -/
theorem localScalars_unit (ht : 0 < t) (h : 11 ≤ 5 * t ^ 4) (h2 : 2 * t ^ 2 ≤ 3) :
    LocalScalars 1 t := by
  have hlo := unit_lower ht h
  have h1 : 1 ≤ t := by
    refine le_of_mul_le_mul_left (ofNat_pos (K := K) (n := 10000) (by decide)) ?_
    exact le_cert (add_le_add hlo (ofNat_nonneg (K := K) 2167)) (by ring_in [t])
  refine localScalars_of_checkAll (J := unitIvl) (point_of_mem (by decide) (by decide) hlo
    (unit_upper h2) (eval_oneP_pos t) ?_ zero_lt_one h1) unit_checks ?_
  · rw [mul_one]
  · rw [esum_four_two, esum_four_one]
    exact le_cert h (by ring_in [t])

theorem restoreScalars_unit (ht : 0 < t) (h2 : 2 * t ^ 2 ≤ 3) : RestoreScalars 1 t := by
  have hu := unit_upper h2
  have h0 := le_of_lt ht
  refine ⟨?_, le_cert h2 (by ring_in [t]), ?_⟩
  · refine le_of_mul_le_mul_left (ofNat_pos (K := K) (n := 1000 ^ 3) (by decide)) ?_
    have h3 := pow_le_pow_left (mul_nn (ofNat_nonneg _) h0) hu 3
    exact le_cert (add_le_add h3 (ofNat_nonneg (K := K) (2 * 1000 ^ 3 - 1225 ^ 3)))
      (by ring_in [t])
  · refine le_of_mul_le_mul_left (ofNat_pos (K := K) (n := 1000) (by decide)) ?_
    exact le_cert (add_le_add (mul_le_left (ofNat_nonneg (K := K) 4) hu)
      (ofNat_nonneg (K := K) 100)) (by ring_in [t])

end Taletskii
