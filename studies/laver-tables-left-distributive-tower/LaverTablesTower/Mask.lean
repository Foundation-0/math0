import LaverTablesTower.Bound

/-!
# The finite maximal-mask partition lemma
-/
namespace LaverTablesTower

/-- The row of `z` contains every submask of `z`. -/
def Full (z : Nat) : Prop := ∀ w, Sub w z → ∃ u, dot z u = w

/-- Number of ones among the first `m` bits. -/
def pop : Nat → Nat → Nat
  | 0, _ => 0
  | m + 1, z => pop m z + (if z.testBit m then 1 else 0)

/-- Aligned block condition, with block sizes at most `2 ^ a`. -/
def Blk (a z : Nat) : Prop := ∀ s, z.testBit s = true → ∃ e c, e ≤ a ∧ 2 ^ e ∣ c ∧ c ≤ s ∧
  s < c + 2 ^ e ∧ z / 2 ^ c % 2 ^ 2 ^ e = 2 ^ 2 ^ e - 1 ∧ Pc (2 ^ e) (z / 2 ^ (c + 2 ^ e))

theorem low_bit {v : Nat} (h : v ≠ 0) : ∃ s h, v = 2 ^ s * (2 * h + 1) := by
  have : ¬ 2 ^ v ∣ v := by
    intro hd
    have := Nat.le_of_dvd (by omega) hd
    have : v < 2 ^ v := Nat.lt_two_pow_self
    omega
  obtain ⟨f, q, _, hq⟩ := odd_part this
  exact ⟨f, q, hq⟩

theorem Blk.full {a z : Nat} (h : Blk a z) : Full z := by
  intro w hw
  have key : ∀ v, (∃ u, dot z u = v) → w ≤ v → ∃ u, dot z u = w := by
    intro v
    induction v using Nat.strongRecOn with
    | ind v ih =>
    rintro ⟨u, hu⟩ hle
    by_cases heq : v = w
    · exact ⟨u, by rw [hu, heq]⟩
    have hv0 : v ≠ 0 := by omega
    obtain ⟨u, rfl⟩ : ∃ u', u = u' + 1 := by
      cases u with
      | zero => rw [dot_zero] at hu; omega
      | succ u => exact ⟨u, rfl⟩
    have hs : Sub v z := by rw [← hu]; exact sub_dot _ _
    have hnext : dot z u = dot (v - 1) z := by rw [dot_step_pos (by omega), hu]
    have hlt := dot_le (v - 1) z
    refine ih _ (by omega) ⟨u, hnext⟩ ?_
    obtain ⟨s, t, hst⟩ := low_bit hv0
    have hbit : v.testBit s = true := by
      rw [bit_iff, hst, Nat.pow_succ, Nat.mul_mod_mul_left]
      have : (2 * t + 1) % 2 = 1 := by omega
      rw [this, Nat.mul_one]; exact Nat.le_refl _
    obtain ⟨e, c, _, hc, hcs, hsc, hb, hpc⟩ := h s (hs s hbit)
    have hp := Nat.two_pow_pos c
    have hn := Nat.two_pow_pos (2 ^ e)
    -- `v = 2 ^ c * V`
    obtain ⟨V, hV⟩ : 2 ^ c ∣ v :=
      ⟨2 ^ (s - c) * (2 * t + 1), by
        rw [← Nat.mul_assoc, ← Nat.pow_add, hst]; congr 2; omega⟩
    have hVv : v / 2 ^ c = V := by rw [hV, Nat.mul_div_cancel_left _ hp]
    have hdV := Nat.div_add_mod V (2 ^ 2 ^ e)
    have hE : V % 2 ^ 2 ^ e ≠ 0 := by
      intro h0
      obtain ⟨V', hV'⟩ := Nat.dvd_of_mod_eq_zero h0
      rw [hV', ← Nat.mul_assoc, ← Nat.pow_add] at hV
      have h1 : 2 ^ (s + 1) ∣ v :=
        Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega)) ⟨V', hV⟩
      rw [bit_iff, Nat.mod_eq_zero_of_dvd h1] at hbit
      have := Nat.two_pow_pos s
      omega
    have hEl := Nat.mod_lt V hn
    have hX : Pc (2 ^ e) (V / 2 ^ 2 ^ e) := by
      apply hpc.sub
      have := hs.div (c + 2 ^ e)
      rw [Nat.pow_add, ← Nat.div_div_eq_div_mul, hVv] at this
      rwa [Nat.pow_add]
    -- `v - 1 = 2 ^ c * Q + (2 ^ c - 1)`
    have hQ : V - 1 = 2 ^ 2 ^ e * (V / 2 ^ 2 ^ e) + (V % 2 ^ 2 ^ e - 1) := by omega
    have hv1 : v - 1 = 2 ^ c * (V - 1) + (2 ^ c - 1) := by
      obtain ⟨V', rfl⟩ : ∃ V', V = V' + 1 := ⟨V - 1, by
        have : V ≠ 0 := by intro h; rw [h] at hV; omega
        omega⟩
      rw [hV, Nat.mul_add, Nat.add_sub_cancel]; omega
    have hyp : Hyp (V - 1) c := by
      intro X' hs' ρ hρ
      have hdX := Nat.div_add_mod X' (2 ^ 2 ^ e)
      have h1 := hs'.mod_le (2 ^ e)
      have h2 := hs'.div (2 ^ e)
      rw [hQ, mul_add_mod_low (by omega)] at h1
      rw [hQ, mul_add_div_low (by omega)] at h2
      rw [← hdX]
      exact absorb_two (hX.sub h2) (by omega) hc ρ hρ
    have hdz := Nat.div_add_mod z (2 ^ c)
    have hval := shift_formula hyp (z / 2 ^ c) (z % 2 ^ c) (Nat.mod_lt _ hp)
    have hlp : Lp (2 ^ c * (V - 1)) (2 ^ e) := by
      rw [hQ]; exact absorb_shift hX (by omega) hc
    rw [hdz, ← hv1, hlp.congr (w' := 2 ^ 2 ^ e - 1)
      (by rw [hb, Nat.mod_eq_of_lt (by omega)]), hlp.neg_one] at hval
    rw [hval]
    have hdw := Nat.div_add_mod w (2 ^ c)
    have hml := hw.mod_le c
    have hwV : w / 2 ^ c < V := by
      rw [Nat.div_lt_iff_lt_mul hp, Nat.mul_comm, ← hV]; omega
    have : 2 ^ c * (w / 2 ^ c) ≤ 2 ^ c * (V - 1) := Nat.mul_le_mul_left _ (by omega)
    omega
  obtain ⟨B, hB⟩ : ∃ B, z < 2 ^ B := ⟨_, Nat.lt_two_pow_self⟩
  exact key z ⟨_, dot_neg_one hB⟩ hw.le

/-! ### Period of a full mask -/

theorem index_of_top {z p u : Nat} (h : IsOrd z p) (hu : dot z u = z) : 2 ^ p ∣ u + 1 := by
  rw [← h.zero_iff]
  rcases Nat.eq_zero_or_pos (dot z (u + 1)) with h0 | h0
  · exact h0
  · exfalso
    rw [dot_step_pos (by omega)] at hu
    have := dot_le (dot z (u + 1) - 1) z
    have := dot_le z (u + 1)
    omega

theorem top_add_bit {M y i : Nat} (hy : y < 2 ^ M) (hi : i < M) :
    (2 ^ M + y).testBit i = y.testBit i := by
  have h3 : (2 ^ M + y) % 2 ^ M = y := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt hy]
  have h4 := Nat.testBit_mod_two_pow (2 ^ M + y) M i
  rw [h3] at h4; rw [h4]; simp [hi]

theorem sub_top {M y : Nat} (hy : y < 2 ^ M) : Sub y (2 ^ M + y) := by
  intro i hi
  rcases Nat.lt_or_ge i M with h | h
  · rw [top_add_bit hy h]; exact hi
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by omega) h))] at hi
    exact absurd hi (by simp)

theorem pop_top {M y : Nat} (hy : y < 2 ^ M) : pop (M + 1) (2 ^ M + y) = pop M y + 1 := by
  have h1 : (2 ^ M + y).testBit M = true := by
    rw [bit_iff, Nat.mod_eq_of_lt (by rw [Nat.pow_succ]; omega)]; omega
  have h2 : ∀ k, k ≤ M → pop k (2 ^ M + y) = pop k y := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih => intro hk; simp only [pop]; rw [ih (by omega), top_add_bit hy (by omega)]
  simp only [pop, h1, ite_true]; rw [h2 M (Nat.le_refl _)]

theorem Full.isOrd : ∀ m {z}, z < 2 ^ m → Full z → IsOrd z (pop m z) := by
  intro m
  induction m with
  | zero =>
    intro z hz _
    have : z = 0 := by simpa using hz
    subst this
    obtain ⟨o, ho⟩ := isOrd_exists 0
    have := (Lp.zero 0).le ho
    have : o = 0 := by omega
    subst this; exact ho
  | succ m ih =>
    intro z hz hF
    by_cases hc : z < 2 ^ m
    · have : z.testBit m = false := Nat.testBit_lt_two_pow hc
      simp only [pop, this]
      exact ih hc hF
    · rw [Nat.pow_succ] at hz
      obtain ⟨y, rfl⟩ : ∃ y, z = 2 ^ m + y := ⟨z - 2 ^ m, by omega⟩
      have hy : y < 2 ^ m := by omega
      have hFy : Full y := by
        intro w hw
        obtain ⟨u, hu⟩ := hF w (hw.trans (sub_top hy))
        refine ⟨u, ?_⟩
        have := hw.le
        rw [← dot_mod_top hy, hu, Nat.mod_eq_of_lt (by omega)]
      have hp := ih hy hFy
      rw [pop_top hy]
      obtain ⟨o, ho⟩ := isOrd_exists (2 ^ m + y)
      have h1 := (Lp.top ((hp.zero_iff _).2 (Nat.dvd_refl _)) hy).le ho
      have h2 : pop m y ≤ o := by
        have h3 : Lp y o := by
          show dot y (2 ^ o) = 0
          rw [← dot_mod_top hy, (ho.zero_iff _).2 (Nat.dvd_refl _), Nat.zero_mod]
        exact h3.le hp
      rcases Nat.lt_or_ge (pop m y) o with h3 | h3
      · have : o = pop m y + 1 := by omega
        rw [← this]; exact ho
      · exfalso
        have h4 : o = pop m y := by omega
        obtain ⟨u, hu⟩ := hF y (sub_top hy)
        obtain ⟨u', hu'⟩ := hF (2 ^ m + y) (fun _ h => h)
        have e1 : dot y u = y := by rw [← dot_mod_top hy, hu, Nat.mod_eq_of_lt hy]
        have e2 : dot y u' = y := by
          rw [← dot_mod_top hy, hu', Nat.add_mod_left, Nat.mod_eq_of_lt hy]
        have d1 := index_of_top hp e1
        have d2 := index_of_top hp e2
        rw [← h4] at d1 d2
        have h5 := row_congr ho (j := 2 ^ (2 ^ m + y) - 1 - u % 2 ^ (2 ^ m + y))
          (k := 2 ^ (2 ^ m + y) - 1 - u' % 2 ^ (2 ^ m + y)) (w := u)
          (Nat.dvd_trans (Nat.pow_dvd_pow 2 (isOrd_le ho Nat.lt_two_pow_self)) (dvd_index _ u))
          (by
            have h6 := Nat.dvd_trans (Nat.pow_dvd_pow 2
              (isOrd_le ho Nat.lt_two_pow_self)) (dvd_index (2 ^ m + y) u')
            have h7 : 2 ^ (2 ^ m + y) - 1 - u' % 2 ^ (2 ^ m + y) + u + 1 + (u' + 1) =
              (2 ^ (2 ^ m + y) - 1 - u' % 2 ^ (2 ^ m + y) + u' + 1) + (u + 1) := by omega
            exact (Nat.dvd_add_left d2).1 (h7 ▸ Nat.dvd_add h6 d1))
        have h8 : dot (2 ^ m + y) u = dot (2 ^ m + y) u' := h5
        rw [hu, hu'] at h8
        have := Nat.two_pow_pos m
        omega

/-! ### Building the partition -/

theorem pop_append {t L z : Nat} (hL : L < 2 ^ t) : ∀ m,
    pop (m + t) (2 ^ t * z + L) = pop m z + pop t L := by
  have low : ∀ k, k ≤ t → pop k (2 ^ t * z + L) = pop k L := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk; simp only [pop]
      have hk2 : k < t := by omega
      have : (2 ^ t * z + L).testBit k = L.testBit k := by
        rw [Nat.testBit_two_pow_mul_add _ hL]; simp [hk2]
      rw [ih (by omega), this]
  intro m
  induction m with
  | zero => rw [Nat.zero_add, low t (Nat.le_refl _)]; simp [pop]
  | succ m ih =>
    have e : m + 1 + t = m + t + 1 := by omega
    rw [e]; simp only [pop]
    have : (2 ^ t * z + L).testBit (m + t) = z.testBit m := by
      rw [Nat.testBit_two_pow_mul_add _ hL]
      have : ¬ m + t < t := by omega
      simp [this]
    rw [ih, this]
    omega

theorem pop_zero : ∀ m, pop m 0 = 0 := by
  intro m; induction m with
  | zero => rfl
  | succ m ih => simp [pop, ih]

theorem pop_full : ∀ m, pop m (2 ^ m - 1) = m := by
  intro m; induction m with
  | zero => rfl
  | succ m ih =>
    have hp := Nat.two_pow_pos m
    have : 2 ^ (m + 1) - 1 = 2 ^ m + (2 ^ m - 1) := by rw [Nat.pow_succ]; omega
    rw [this, pop_top (by omega), ih]

theorem pop_compl : ∀ m {Z W}, Z + W + 1 = 2 ^ m → pop m Z + pop m W = m := by
  intro m
  induction m with
  | zero => intro Z W _; rfl
  | succ m ih =>
    have hp := Nat.two_pow_pos m
    have small : ∀ z, z < 2 ^ m → pop (m + 1) z = pop m z := by
      intro z hz; simp [pop, Nat.testBit_lt_two_pow hz]
    have main : ∀ Z W, W < 2 ^ m → Z + W + 1 = 2 ^ (m + 1) →
        pop (m + 1) Z + pop (m + 1) W = m + 1 := by
      intro Z W hW h
      rw [Nat.pow_succ] at h
      obtain ⟨y, rfl⟩ : ∃ y, Z = 2 ^ m + y := ⟨Z - 2 ^ m, by omega⟩
      have := ih (Z := y) (W := W) (by omega)
      rw [pop_top (by omega), small W hW]; omega
    intro Z W h
    by_cases hW : W < 2 ^ m
    · exact main Z W hW h
    · rw [Nat.add_comm (pop _ Z)]
      exact main W Z (by rw [Nat.pow_succ] at h; omega) (by omega)

theorem Pc.of_pop : ∀ m {z}, z < 2 ^ m → Pc (pop m z) z := by
  intro m
  induction m with
  | zero => intro z hz; have : z = 0 := by simpa using hz
            subst this; exact .zero _
  | succ m ih =>
    intro z hz
    by_cases hc : z < 2 ^ m
    · simp only [pop, Nat.testBit_lt_two_pow hc]; exact ih hc
    · rw [Nat.pow_succ] at hz
      obtain ⟨y, rfl⟩ : ∃ y, z = 2 ^ m + y := ⟨z - 2 ^ m, by omega⟩
      rw [pop_top (by omega)]; exact .top (ih (by omega)) (by omega)

theorem Blk.mono {a b z : Nat} (h : Blk a z) (hab : a ≤ b) : Blk b z := by
  intro s hs
  obtain ⟨e, c, he, r⟩ := h s hs
  exact ⟨e, c, by omega, r⟩

theorem Blk.append {a z L : Nat} (h : Blk a z)
    (hL : L = 0 ∨ L = 2 ^ 2 ^ a - 1 ∧ Pc (2 ^ a) z) : Blk a (2 ^ 2 ^ a * z + L) := by
  have hn := Nat.two_pow_pos (2 ^ a)
  have hlt : L < 2 ^ 2 ^ a := by omega
  intro s hs
  rw [Nat.testBit_two_pow_mul_add _ hlt] at hs
  split at hs
  · rename_i hlow
    rcases hL with h0 | ⟨h0, hz⟩
    · rw [h0] at hs; simp at hs
    · refine ⟨a, 0, Nat.le_refl _, Nat.dvd_zero _, Nat.zero_le _, by omega, ?_, ?_⟩
      · rw [Nat.pow_zero, Nat.div_one, mul_add_mod_low hlt, h0]
      · rw [Nat.zero_add, mul_add_div_low hlt]; exact hz
  · rename_i hhigh
    obtain ⟨e, c, he, hc, h1, h2, h3, h4⟩ := h _ hs
    have hd : ∀ k, (2 ^ 2 ^ a * z + L) / 2 ^ (k + 2 ^ a) = z / 2 ^ k := by
      intro k
      rw [Nat.add_comm k, Nat.pow_add, ← Nat.div_div_eq_div_mul, mul_add_div_low hlt]
    refine ⟨e, c + 2 ^ a, he, Nat.dvd_add hc (Nat.pow_dvd_pow 2 he), by omega, by omega, ?_, ?_⟩
    · rw [hd]; exact h3
    · have : c + 2 ^ a + 2 ^ e = (c + 2 ^ e) + 2 ^ a := by omega
      rw [this, hd]; exact h4

structure Pair (a i j Z W : Nat) : Prop where
  compl : Z + W + 1 = 2 ^ (i + j)
  blkZ : Blk a Z
  blkW : Blk a W
  popZ : pop (i + j) Z = i
  popW : pop (i + j) W = j

theorem Pair.mono {a i j Z W : Nat} (h : Pair a i j Z W) : Pair (a + 1) i j Z W :=
  ⟨h.compl, h.blkZ.mono (by omega), h.blkW.mono (by omega), h.popZ, h.popW⟩

theorem Pair.symm {a i j Z W : Nat} (h : Pair a i j Z W) : Pair a j i W Z :=
  ⟨by rw [Nat.add_comm j, ← h.compl]; omega, h.blkW, h.blkZ,
    by rw [Nat.add_comm j]; exact h.popW, by rw [Nat.add_comm j]; exact h.popZ⟩

theorem Pair.append {a i j Z W : Nat} (h : Pair a i j Z W) (hi : i ≤ 2 ^ a) :
    Pair a (i + 2 ^ a) j (2 ^ 2 ^ a * Z + (2 ^ 2 ^ a - 1)) (2 ^ 2 ^ a * W + 0) := by
  have hn := Nat.two_pow_pos (2 ^ a)
  have hc := h.compl
  have e : i + 2 ^ a + j = (i + j) + 2 ^ a := by omega
  have pZ := Pc.of_pop (i + j) (z := Z) (by omega)
  rw [h.popZ] at pZ
  refine ⟨?_, h.blkZ.append (.inr ⟨rfl, pZ.mono hi⟩), h.blkW.append (.inl rfl), ?_, ?_⟩
  · rw [e, Nat.add_comm (i + j), Nat.pow_add, ← hc]
    simp only [Nat.mul_add]; omega
  · rw [e, pop_append (by omega), h.popZ, pop_full]
  · rw [e, pop_append (by omega), h.popW, pop_zero, Nat.add_zero]

theorem pair_exists : ∀ a i j, 1 ≤ i → 1 ≤ j → i ≤ 2 ^ a → j ≤ 2 ^ a →
    ∃ Z W, Pair a i j Z W := by
  intro a
  induction a with
  | zero =>
    intro i j hi hj hi' hj'
    have : i = 1 := by simp at hi'; omega
    have : j = 1 := by simp at hj'; omega
    subst i j
    have b1 : Blk 0 1 := by
      intro s hs
      have : s = 0 := by
        rcases s with _ | s
        · rfl
        · rw [Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega))] at hs
          exact absurd hs (by simp)
      subst this
      exact ⟨0, 0, Nat.le_refl _, ⟨0, rfl⟩, Nat.le_refl _, by decide, by decide, .zero _⟩
    have b2 : Blk 0 2 := by
      have := Blk.append (L := 0) b1 (.inl rfl)
      exact this
    exact ⟨2, 1, rfl, b2, b1, by decide, by decide⟩
  | succ a ih =>
    intro i j hi hj hi' hj'
    rw [Nat.pow_succ] at hi' hj'
    by_cases h1 : i ≤ 2 ^ a
    · by_cases h2 : j ≤ 2 ^ a
      · obtain ⟨Z, W, h⟩ := ih i j hi hj h1 h2
        exact ⟨Z, W, h.mono⟩
      · obtain ⟨Z, W, h⟩ := ih i (j - 2 ^ a) hi (by omega) h1 (by omega)
        have h3 := (h.symm.append (by omega)).symm
        rw [Nat.sub_add_cancel (by omega)] at h3
        exact ⟨_, _, h3.mono⟩
    · by_cases h2 : j ≤ 2 ^ a
      · obtain ⟨Z, W, h⟩ := ih (i - 2 ^ a) j (by omega) hj (by omega) h2
        have h3 := h.append (by omega)
        rw [Nat.sub_add_cancel (by omega)] at h3
        exact ⟨_, _, h3.mono⟩
      · obtain ⟨Z, W, h⟩ := ih (i - 2 ^ a) (j - 2 ^ a) (by omega) (by omega) (by omega) (by omega)
        have h3 := ((h.append (by omega)).symm.append (by omega)).symm
        rw [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)] at h3
        exact ⟨_, _, h3.mono⟩

theorem full_zero : Full 0 := by
  intro w hw
  exact ⟨0, by rw [dot_zero]; exact (Nat.le_zero.1 hw.le).symm⟩

theorem full_ones (m : Nat) : Full (2 ^ m - 1) := by
  intro w hw
  have := hw.le
  have hp := Nat.two_pow_pos m
  exact ⟨w, by rw [full_dot, Nat.mod_eq_of_lt (by omega)]⟩

/-- **Finite maximal-mask partition lemma.**  For all `i j`, the bits `0, …, i + j - 1` split
into complementary masks which are both maximal, with periods exactly `2 ^ i` and `2 ^ j`. -/
theorem partition_lemma (i j : Nat) : ∃ Z W, Z + W + 1 = 2 ^ (i + j) ∧
    Full Z ∧ Full W ∧ IsOrd Z i ∧ IsOrd W j := by
  have fin : ∀ Z W, Z + W + 1 = 2 ^ (i + j) → Full Z → Full W → pop (i + j) Z = i →
      ∃ Z W, Z + W + 1 = 2 ^ (i + j) ∧ Full Z ∧ Full W ∧ IsOrd Z i ∧ IsOrd W j := by
    intro Z W h fZ fW pZ
    have pW := pop_compl _ h
    have h1 := fZ.isOrd (i + j) (by omega)
    have h2 := fW.isOrd (i + j) (by omega)
    have : pop (i + j) W = j := by omega
    rw [pZ] at h1; rw [this] at h2
    exact ⟨Z, W, h, fZ, fW, h1, h2⟩
  have hp := Nat.two_pow_pos (i + j)
  rcases Nat.eq_zero_or_pos i with hi | hi
  · exact fin 0 (2 ^ (i + j) - 1) (by omega) full_zero (full_ones _) (by rw [pop_zero, hi])
  rcases Nat.eq_zero_or_pos j with hj | hj
  · exact fin (2 ^ (i + j) - 1) 0 (by omega) (full_ones _) full_zero (by rw [pop_full]; omega)
  · have h1 : i + j < 2 ^ (i + j) := Nat.lt_two_pow_self
    obtain ⟨Z, W, h⟩ := pair_exists (i + j) i j hi hj (by omega) (by omega)
    exact fin Z W h.compl h.blkZ.full h.blkW.full h.popZ

/-- Soundness: any such partition of width `m` witnesses `i + j = m`. -/
theorem partition_sound {m i j Z W : Nat} (h : Z + W + 1 = 2 ^ m) (fZ : Full Z) (fW : Full W)
    (hZ : IsOrd Z i) (hW : IsOrd W j) : i + j = m := by
  have h1 := (fZ.isOrd m (by omega)).unique hZ
  have h2 := (fW.isOrd m (by omega)).unique hW
  have := pop_compl m h
  omega

end LaverTablesTower
