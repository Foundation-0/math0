import A380592Congruence.Modular

/-!
# The prime congruence

For a prime `p` and `k ≥ 1`, the count `a (p * k)` is divisible by `p` when `p` divides
`(-2) ^ k - 1`, and is congruent to `a k` otherwise. The cases `p = 2` and `p = 3` need no separate
treatment. The hypothesis `k ≥ 1` is needed, because `a 0 = 1` and `(-2) ^ 0 - 1 = 0`.
-/

namespace A380592

/-- A quotient bound that avoids `Nat.div_lt_of_lt_mul`, whose core proof uses choice. -/
theorem div_lt {x p k : Nat} (h : x < p * k) : x / p < k := Nat.lt_of_not_le fun hk =>
  absurd (Nat.lt_of_lt_of_le h (Nat.le_trans (Nat.mul_le_mul_left p hk) (Nat.mul_div_le x p)))
    (Nat.lt_irrefl _)

/-- The `p * k` teams arranged in `k` blocks of `p`. -/
theorem a_mul (p k : Nat) (hp : 0 < p) : a (p * k) = card (LevelTable (Fin k × Fin p)) :=
  card_level_congr
    (fun x => (⟨x.val / p, div_lt x.isLt⟩, ⟨x.val % p, Nat.mod_lt _ hp⟩))
    (fun u => ⟨p * u.1.val + u.2.val, by
      have h1 : p * u.1.val + u.2.val < p * (u.1.val + 1) := by
        rw [Nat.mul_succ]; exact Nat.add_lt_add_left u.2.isLt _
      exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_left p u.1.isLt)⟩)
    (fun x => Fin.ext (Nat.div_add_mod x.val p))
    (fun u => Prod.ext
      (Fin.ext (by
        show (p * u.1.val + u.2.val) / p = u.1.val
        rw [Nat.add_comm, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt u.2.isLt, Nat.zero_add]))
      (Fin.ext (by
        show (p * u.1.val + u.2.val) % p = u.2.val
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt u.2.isLt])))

/-- **Orbit reduction.** `a (p * k)` is congruent to the number of level tables fixed by all block
rotations. -/
theorem orbit_reduction {q : Nat} (hp : Prime (q + 1)) (k : Nat) :
    ∃ m, a ((q + 1) * k) =
      card {T : LevelTable (Fin k × Fin (q + 1)) // ∀ c, act c T = T} + (q + 1) * m := by
  rw [a_mul (q + 1) k (Nat.succ_pos q)]
  obtain ⟨m, hm⟩ := fixed_all hp (act (k := k)) act_period act_comm
  exact ⟨m, hm.trans (congrArg (· + (q + 1) * m) (card_unique _ _))⟩

/-- `a (p * k)` is congruent to `a k` times a geometric sum with ratio `(-2) ^ k`. -/
theorem a_mul_cong_geom {q k : Nat} (hp : Prime (q + 1)) (hk : 1 ≤ k) :
    Cong (q + 1) (a ((q + 1) * k)) (a k * geom ((-2) ^ k) (q + 1)) := by
  obtain ⟨m, hm⟩ := orbit_reduction hp k
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
  rw [card_fixed] at hm
  refine (Cong.of_eq_add hm).trans ?_
  rw [Int.natCast_mul]
  refine Cong.mul_left _ ?_
  have := sum_cong_geom (p := q + 1) ((-2) ^ (j + 1)) (q + 1) 1
    (fun h => (2 ^ h.val * choose q h.val) ^ (j + 1)) fun h => by
      rw [Int.one_mul, Int.natCast_pow, ← Int.pow_mul, Nat.mul_comm (j + 1), Int.pow_mul]
      exact (pattern_cong hp (Nat.le_of_lt_succ h.isLt)).pow (j + 1)
  rwa [Int.one_mul] at this

/-- **Prime congruence, divisible case.** -/
theorem dvd_a_mul {p k : Nat} (hp : Prime p) (hk : 1 ≤ k) (h : (p : Int) ∣ (-2) ^ k - 1) :
    p ∣ a (p * k) := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 :=
    ⟨p - 1, (Nat.sub_add_cancel (Nat.le_trans (Nat.le_succ 1) hp.1)).symm⟩
  have h1 := (a_mul_cong_geom hp hk).trans
    (((geom_period hp (fermat_neg_two hp k)).1 h).mul_left (a k))
  rw [Int.mul_zero] at h1
  exact Nat.dvd_of_mod_eq_zero ((Cong.nat_mod (n := 0) h1).trans (Nat.zero_mod _))

/-- **Prime congruence, remaining case.** -/
theorem a_mul_mod {p k : Nat} (hp : Prime p) (hk : 1 ≤ k) (h : ¬ (p : Int) ∣ (-2) ^ k - 1) :
    a (p * k) % p = a k % p := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 :=
    ⟨p - 1, (Nat.sub_add_cancel (Nat.le_trans (Nat.le_succ 1) hp.1)).symm⟩
  have h1 := (a_mul_cong_geom hp hk).trans
    (((geom_period hp (fermat_neg_two hp k)).2 h).mul_left (a k))
  rw [Int.mul_one] at h1
  exact h1.nat_mod

/-- **The prime congruence for A380592.** For every prime `p` and every `k ≥ 1`, the remainder of
`a (p * k)` modulo `p` is zero if `p` divides `(-2) ^ k - 1`, and the remainder of `a k`
otherwise. -/
theorem prime_congruence (p k : Nat) (hp : Prime p) (hk : 1 ≤ k) :
    a (p * k) % p = if (p : Int) ∣ (-2) ^ k - 1 then 0 else a k % p := by
  by_cases h : (p : Int) ∣ (-2) ^ k - 1
  · simp only [h, ↓reduceIte]; exact Nat.mod_eq_zero_of_dvd (dvd_a_mul hp hk h)
  · simp only [h, ↓reduceIte]; exact a_mul_mod hp hk h

/-! ## Special cases -/

theorem two_prime : Prime 2 := ⟨Nat.le_refl 2, fun d h => by
  have h1 := Nat.le_of_dvd Nat.two_pos h
  match d, h1 with
  | 0, _ => exact absurd (Nat.eq_zero_of_zero_dvd h) (by decide)
  | 1, _ => exact Or.inl rfl
  | 2, _ => exact Or.inr rfl⟩

theorem three_prime : Prime 3 := ⟨by decide, fun d h => by
  have h1 := Nat.le_of_dvd (by decide) h
  match d, h1 with
  | 0, _ => exact absurd (Nat.eq_zero_of_zero_dvd h) (by decide)
  | 1, _ => exact Or.inl rfl
  | 2, _ => exact absurd h (by decide)
  | 3, _ => exact Or.inr rfl⟩

/-- The divisibility never holds for `p = 2`. -/
theorem two_not_dvd {k : Nat} (hk : 1 ≤ k) : ¬ ((2 : Nat) : Int) ∣ (-2) ^ k - 1 := fun h => by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
  have h2 : ((2 : Nat) : Int) ∣ (-2) ^ (j + 1) :=
    ⟨(-2) ^ j * -1, by rw [Int.pow_succ, Int.mul_left_comm]; rfl⟩
  have h3 := Int.dvd_sub h2 h
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.neg_add, ← Int.add_assoc, Int.add_right_neg] at h3
  exact absurd h3 (by decide)

/-- The divisibility always holds for `p = 3`. -/
theorem three_dvd (k : Nat) : ((3 : Nat) : Int) ∣ (-2) ^ k - 1 := by
  have h : Cong 3 (-2) 1 := ⟨-1, rfl⟩
  have := h.pow k
  rw [Int.one_pow] at this
  exact this.dvd

/-- `p = 2`: doubling the number of teams keeps the parity of the count. -/
theorem parity {k : Nat} (hk : 1 ≤ k) : a (2 * k) % 2 = a k % 2 :=
  a_mul_mod two_prime hk (two_not_dvd hk)

/-- `p = 3`: the count is divisible by three whenever the number of teams is a positive multiple
of three. -/
theorem three_dvd_a {k : Nat} (hk : 1 ≤ k) : 3 ∣ a (3 * k) :=
  dvd_a_mul three_prime hk (three_dvd k)

/-! ## Small values and necessary hypotheses -/

/-- With no teams there is one table, the empty one. -/
theorem a_zero : a 0 = 1 := by decide +kernel

theorem a_one : a 1 = 1 := by decide +kernel

theorem a_two : a 2 = 3 := by decide +kernel

/-- Exhaustive check of all 729 tables on three teams. -/
theorem a_three : a 3 = 27 := by decide +kernel

/-- `k = 1`: for a prime other than three, `a p` leaves remainder one. -/
theorem a_prime {p : Nat} (hp : Prime p) (h3 : p ≠ 3) : a p % p = 1 := by
  have h : ¬ (p : Int) ∣ (-2) ^ 1 - 1 := fun h => by
    have h' := Int.natAbs_dvd_natAbs.mpr h
    rw [Int.natAbs_natCast] at h'
    rcases three_prime.2 p h' with e | e
    · subst e; exact absurd hp.1 (by decide)
    · exact h3 e
  have := a_mul_mod hp (Nat.le_refl 1) h
  rwa [Nat.mul_one, a_one, Nat.mod_eq_of_lt hp.1] at this

/-- The congruence fails for `k = 0`, for every prime. Hence `k ≥ 1` cannot be dropped. -/
theorem fails_at_zero {p : Nat} (hp : Prime p) :
    ¬ a (p * 0) % p = if (p : Int) ∣ (-2) ^ 0 - 1 then 0 else a 0 % p := by
  have h : (p : Int) ∣ (-2) ^ 0 - 1 := ⟨0, (Int.mul_zero _).symm⟩
  simp only [h, ↓reduceIte]
  rw [Nat.mul_zero, a_zero, Nat.mod_eq_of_lt hp.1]
  exact Nat.one_ne_zero

end A380592
