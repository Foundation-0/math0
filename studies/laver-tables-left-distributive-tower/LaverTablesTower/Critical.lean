import LaverTablesTower.Finite

/-!
# The action of a row on the codes `-2 ^ k`

Every left translation of `A_m` sends the code of a position `k` to the code of a position
`act a k`.  This is the exact finite form of an embedding acting on its critical points.
-/
namespace LaverTablesTower
namespace A
variable {m : Nat}

theorem code_idem (m k : Nat) : comp (code m k) (code m k) = code m k := by
  apply ext_cmask
  show cmask m (laverComp m _ _) = _
  rw [cmask_comp, cmask_code, full_dot]
  exact Nat.mod_eq_of_lt (by have := Nat.two_pow_pos (min k m); omega)

/-- The position to which the row of `a` sends the position `k`. -/
def act (a : A m) (k : Nat) : Nat := Nat.log2 (2 ^ m - (mul a (code m k)).val)

/-- **Rows permute the codes upwards**: `a * (-2 ^ k) = -2 ^ (act a k)`. -/
theorem mul_code (a : A m) (k : Nat) : mul a (code m k) = code m (act a k) := by
  have h : comp (mul a (code m k)) (mul a (code m k)) = mul a (code m k) := by
    rw [← mul_comp, code_idem]
  obtain ⟨t, ht, h1⟩ := (idem_iff _).1 h
  have h2 : 2 ^ t ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) ht
  have : act a k = t := by
    unfold act; rw [h1]
    show Nat.log2 (2 ^ m - (2 ^ m - 2 ^ min t m)) = t
    rw [Nat.min_eq_left ht]
    have hq := Nat.two_pow_pos t
    have : 2 ^ m - (2 ^ m - 2 ^ t) = 2 ^ t := by omega
    rw [this, Nat.log2_two_pow]
  rw [this, h1]

theorem act_le (a : A m) (k : Nat) : act a k ≤ m := by
  have hp := Nat.two_pow_pos m
  have h1 := (mul a (code m k)).isLt
  have h2 : Nat.log2 (2 ^ m - (mul a (code m k)).val) < m + 1 :=
    (Nat.log2_lt (by omega)).2 (by rw [Nat.pow_succ]; omega)
  unfold act; omega

theorem code_inj {j k : Nat} (hj : j ≤ m) (hk : k ≤ m) (h : code m j = code m k) : j = k :=
  (reading m).code_inj hj hk h

theorem act_unique {a : A m} {k t : Nat} (ht : t ≤ m) (h : mul a (code m k) = code m t) :
    act a k = t := code_inj (act_le a k) ht (by rw [← mul_code, h])

/-- The action turns composition into composition of functions. -/
theorem act_comp (a b : A m) (k : Nat) : act (comp a b) k = act a (act b k) :=
  act_unique (act_le _ _) (by rw [comp_mul, mul_code, mul_code])

theorem act_zero (k : Nat) (hk : k ≤ m) : act (cls m 0) k = k :=
  act_unique hk (zero_mul _)

/-- The action of a product: `(a * b)` moves `act a k` to `act a (act b k)`. -/
theorem act_mul (a b : A m) (k : Nat) : act (mul a b) (act a k) = act a (act b k) :=
  act_unique (act_le _ _) (by rw [← mul_code, ← mul_distrib, mul_code, mul_code])

theorem act_mono (a : A m) {j k : Nat} (h : j ≤ k) (hk : k ≤ m) : act a j ≤ act a k := by
  have h1 : code m j = comp (code m j) (code m k) :=
    isComp_iff.1 ((le_iff (show j ≤ m by omega) hk).2 h)
  have h2 := congrArg (mul a) h1
  rw [mul_comp, mul_code, mul_code] at h2
  exact (le_iff (act_le _ _) (act_le _ _)).1 (isComp_iff.2 h2)

/-- `act a k = m` exactly when the period of `a` divides `2 ^ k`. -/
theorem act_eq_top_iff (a : A m) {k : Nat} (hk : k ≤ m) :
    act a k = m ↔ per m a.val ∣ 2 ^ k := by
  have h0 : act a k = m ↔ mul a (code m k) = cls m 0 := by
    constructor
    · intro h; rw [mul_code, h, code_top]
    · intro h; exact act_unique (Nat.le_refl m) (by rw [h, code_top])
  have h1 : mul a (code m k) = cls m 0 ↔ laverMul m a.val (code m k).val = 0 := by
    constructor
    · intro h; have := congrArg Fin.val h
      show (mul a (code m k)).val = 0; rw [this]; exact Nat.zero_mod _
    · intro h; apply Fin.ext; show laverMul m _ _ = 0 % 2 ^ m; rw [h, Nat.zero_mod]
  rw [h0, h1, laverMul_eq_zero_iff]
  show per m a.val ∣ 2 ^ m - 2 ^ min k m ↔ _
  rw [Nat.min_eq_left hk]
  have h2 : 2 ^ k ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hk
  have h3 := per_dvd m a.val
  have hq := Nat.two_pow_pos k
  constructor
  · intro h
    have := Nat.dvd_sub h3 h
    have e : 2 ^ m - (2 ^ m - 2 ^ k) = 2 ^ k := by omega
    rwa [e] at this
  · intro h; exact Nat.dvd_sub h3 h

/-- Before it reaches `m`, the action is strictly increasing. -/
theorem act_strictMono (a : A m) {j k : Nat} (h : j < k) (hk : k ≤ m) (hj : act a j < m) :
    act a j < act a k := by
  have h1 := act_mono a (Nat.le_of_lt h) hk
  apply Nat.lt_of_le_of_ne h1
  intro h2
  have h3 : laverMul m a.val (code m j).val = laverMul m a.val (code m k).val := by
    have : mul a (code m j) = mul a (code m k) := by rw [mul_code, mul_code, h2]
    exact congrArg Fin.val this
  rw [laverMul_eq_iff] at h3
  obtain ⟨o, hom, ho⟩ := per_two_pow m a.val
  have hjo : j < o := by
    rcases Nat.lt_or_ge j o with h4 | h4
    · exact h4
    · have := (act_eq_top_iff a (show j ≤ m by omega)).2 (by rw [ho]; exact Nat.pow_dvd_pow 2 h4)
      omega
  rw [ho] at h3
  change (2 ^ m - 2 ^ min j m) % 2 ^ o = (2 ^ m - 2 ^ min k m) % 2 ^ o at h3
  rw [Nat.min_eq_left (by omega), Nat.min_eq_left hk] at h3
  have p1 : 2 ^ k ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hk
  have p2 : 2 ^ (j + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) h
  have p3 := Nat.two_pow_pos j
  rw [Nat.pow_succ] at p2
  -- the difference of the two columns is divisible by `2 ^ o`
  have h5 : 2 ^ o ∣ 2 ^ k - 2 ^ j := by
    have e : 2 ^ k - 2 ^ j = (2 ^ m - 2 ^ j) - (2 ^ m - 2 ^ k) := by omega
    rw [e]
    have a1 := Nat.div_add_mod (2 ^ m - 2 ^ j) (2 ^ o)
    have a2 := Nat.div_add_mod (2 ^ m - 2 ^ k) (2 ^ o)
    rw [h3] at a1
    refine ⟨(2 ^ m - 2 ^ j) / 2 ^ o - (2 ^ m - 2 ^ k) / 2 ^ o, ?_⟩
    rw [Nat.mul_sub]; omega
  have h6 : 2 ^ (j + 1) ∣ 2 ^ k - 2 ^ j := Nat.dvd_trans (Nat.pow_dvd_pow 2 hjo) h5
  have h7 : 2 ^ (j + 1) ∣ 2 ^ k := Nat.pow_dvd_pow 2 h
  have h8 := Nat.dvd_sub h7 h6
  have e2 : 2 ^ k - (2 ^ k - 2 ^ j) = 2 ^ j := by omega
  rw [e2] at h8
  have := Nat.le_of_dvd p3 h8
  rw [Nat.pow_succ] at this; omega

/-- Positions never move down. -/
theorem le_act (a : A m) : ∀ k, k ≤ m → k ≤ act a k := by
  intro k
  induction k with
  | zero => intro _; exact Nat.zero_le _
  | succ k ih =>
    intro hk
    have h1 := ih (by omega)
    rcases Nat.lt_or_eq_of_le (act_le a k) with h | h
    · have := act_strictMono a (show k < k + 1 by omega) hk h; omega
    · have := act_mono a (show k ≤ k + 1 by omega) hk; omega

/-- Rows respect divisibility: `2 ^ k ∣ b` gives `2 ^ (act a k) ∣ a * b`. -/
theorem act_dvd (a b : A m) {k : Nat} (hk : k ≤ m) (h : 2 ^ k ∣ b.val) :
    2 ^ act a k ∣ (mul a b).val := by
  rw [← divides_iff hk] at h
  rw [← divides_iff (act_le _ _)]
  have h1 := congrArg (mul a) (isComp_iff.1 h)
  rw [mul_comp, mul_code] at h1
  exact isComp_iff.2 h1

/-- **Valuation law.**  If `2 ^ k` is the exact power of two in `b`, then `2 ^ (act a k)` is the
exact power of two in `a * b`; when `act a k = m` the product is `0`. -/
theorem act_exact (a b : A m) {k : Nat} (hk : k < m) (h : 2 ^ k ∣ b.val)
    (h' : ¬ 2 ^ (k + 1) ∣ b.val) (ht : act a k < m) :
    2 ^ act a k ∣ (mul a b).val ∧ ¬ 2 ^ (act a k + 1) ∣ (mul a b).val := by
  refine ⟨act_dvd a b (Nat.le_of_lt hk) h, fun hc => ?_⟩
  have h1 := act_strictMono a (Nat.lt_succ_self k) hk ht
  -- `(-2 ^ (k + 1)) ∘ b = -2 ^ k`
  have h2 : comp (code m (k + 1)) b = code m k := by
    apply ext_cmask
    show cmask m (laverComp m _ _) = _
    rw [cmask_comp, cmask_code, full_dot, cmask_code, Nat.min_eq_left hk,
      Nat.min_eq_left (Nat.le_of_lt hk)]
    have a1 := ((reading m).divides_iff (show k ≤ m by omega) b).1 ((divides_iff (by omega) b).2 h)
    have a2 : ¬ cmask m b.val % 2 ^ (k + 1) = 2 ^ (k + 1) - 1 := fun h3 =>
      h' ((divides_iff hk b).1 (((reading m).divides_iff (show k + 1 ≤ m by omega) b).2 h3))
    change cmask m b.val % 2 ^ k = 2 ^ k - 1 at a1
    have hp := Nat.two_pow_pos k
    have a3 := Nat.mod_lt (cmask m b.val) (Nat.two_pow_pos (k + 1))
    have a4 := Nat.mod_mod_of_dvd (cmask m b.val) (Nat.pow_dvd_pow 2 (Nat.le_succ k))
    rw [a1] at a4
    generalize cmask m b.val % 2 ^ (k + 1) = y at *
    rw [Nat.pow_succ] at a2 a3
    rcases Nat.lt_or_ge y (2 ^ k) with h4 | h4
    · rw [Nat.mod_eq_of_lt h4] at a4; exact a4
    · rw [Nat.mod_eq_sub_mod h4, Nat.mod_eq_of_lt (by omega)] at a4; omega
  have h3 := congrArg (mul a) h2
  rw [mul_comp, mul_code, mul_code] at h3
  have h4 := isComp_iff.1 ((divides_iff (show act a k + 1 ≤ m by omega) _).2 hc)
  -- compose with the code of `act a k + 1`
  have h5 : comp (code m (act a k + 1)) (code m (act a (k + 1))) = code m (act a k + 1) :=
    (isComp_iff.1 ((le_iff (show act a k + 1 ≤ m by omega) (act_le a (k + 1))).2 h1)).symm
  have h6 : comp (code m (act a k + 1)) (code m (act a k)) = code m (act a k + 1) := by
    rw [← h3, ← comp_assoc, h5, ← h4]
  have := (le_iff (show act a k + 1 ≤ m by omega) (act_le a k)).1 (isComp_iff.2 h6.symm)
  omega

/-- The row of a code is addition: `(-2 ^ k) ∘ x = -2 ^ k + (x mod 2 ^ k)`, without carries. -/
theorem code_comp_val {k : Nat} (hk : k ≤ m) (x : A m) :
    (comp (code m k) x).val = (2 ^ m - 2 ^ k) + x.val % 2 ^ k := by
  have h1 : 2 ^ k ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hk
  have hp := Nat.two_pow_pos k
  have hx := x.isLt
  show 2 ^ m - 1 - dot (cmask m (code m k).val) (cmask m x.val) = _
  rw [cmask_code, Nat.min_eq_left hk, full_dot]
  have e : cmask m x.val + x.val + 1 = 2 ^ m := by
    unfold cmask; rw [Nat.mod_eq_of_lt hx]; omega
  obtain ⟨t, ht⟩ : 2 ^ k ∣ 2 ^ m := Nat.pow_dvd_pow 2 hk
  have h2 := Nat.div_add_mod (cmask m x.val) (2 ^ k)
  have h3 := Nat.div_add_mod x.val (2 ^ k)
  have h4 := Nat.mod_lt (cmask m x.val) hp
  have h5 := Nat.mod_lt x.val hp
  have h6 : 2 ^ k ∣ cmask m x.val % 2 ^ k + x.val % 2 ^ k + 1 := by
    have : 2 ^ k * (cmask m x.val / 2 ^ k + x.val / 2 ^ k) +
        (cmask m x.val % 2 ^ k + x.val % 2 ^ k + 1) = 2 ^ k * t := by rw [Nat.mul_add]; omega
    exact (Nat.dvd_add_right (Nat.dvd_mul_right _ _)).1 (this ▸ Nat.dvd_mul_right _ _)
  obtain ⟨s, hs⟩ := h6
  have : s = 1 := by
    rcases s with _ | _ | s
    · omega
    · rfl
    · exfalso
      have : 2 ^ k * (s + 1 + 1) = 2 ^ k * s + 2 ^ k + 2 ^ k := by rw [Nat.mul_succ, Nat.mul_succ]
      omega
  rw [this] at hs; omega

/-! ### Carry-free laws for masks -/

/-- Composition only adds digits: every digit of `a` is a digit of `a ∘ b`. -/
theorem comp_extends (a b : A m) {i : Nat} (h : a.val.testBit i = true) :
    (comp a b).val.testBit i = true := by
  have hi : i < m := by
    rcases Nat.lt_or_ge i m with h1 | h1
    · exact h1
    · have : 2 ^ m ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) h1
      have := a.isLt
      rw [Nat.testBit_lt_two_pow (by omega)] at h; exact absurd h (by simp)
  have h1 := cmask_bit a.isLt hi
  have h2 := cmask_bit (comp a b).isLt hi
  rw [show cmask m (comp a b).val = dot (cmask m a.val) (cmask m b.val) from cmask_comp _ _ _] at h2
  apply Classical.byContradiction
  intro h3
  have h4 := sub_dot (cmask m a.val) (cmask m b.val) i (by rw [h2]; simpa using h3)
  rw [h1, h] at h4; exact absurd h4 (by simp)

end A

/-- A mask is maximal exactly when its period is two to the number of its ones. -/
theorem full_iff_ord : ∀ m {z}, z < 2 ^ m → (Full z ↔ IsOrd z (pop m z)) := by
  intro m
  induction m with
  | zero =>
    intro z hz
    have : z = 0 := by simpa using hz
    subst this
    exact ⟨fun h => h.isOrd 0 (by simp), fun _ => full_zero⟩
  | succ m ih =>
    intro z hz
    refine ⟨fun h => h.isOrd (m + 1) hz, fun h => ?_⟩
    have hs : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
    by_cases hc : z < 2 ^ m
    · have : pop (m + 1) z = pop m z := by
        show pop m z + (if z.testBit m then 1 else 0) = _
        rw [Nat.testBit_lt_two_pow hc]; simp
      rw [this] at h; exact (ih hc).2 h
    · obtain ⟨y, rfl⟩ : ∃ y, z = 2 ^ m + y := ⟨z - 2 ^ m, by omega⟩
      have hy : y < 2 ^ m := by omega
      rw [pop_top hy] at h
      obtain ⟨o, ho⟩ := isOrd_exists y
      have h1 : o ≤ pop m y := (Pc.of_pop m hy).lp.le ho
      have h2 : pop m y + 1 ≤ o + 1 :=
        (Lp.top (M := m) ((ho.zero_iff _).2 (Nat.dvd_refl _) : Lp y o) hy).le h
      have h3 : o = pop m y := by omega
      subst h3
      have fy := (ih hy).2 ho
      intro w hw
      -- both lifts of an entry of the row of `y` occur in the row of `2 ^ m + y`
      have red : Sub (w % 2 ^ m) y := by
        have := hw.mod m
        rwa [Nat.add_mod_left, Nat.mod_eq_of_lt hy] at this
      obtain ⟨u, hu⟩ := fy _ red
      have r1 := dot_mod_top hy u
      have r2 := dot_mod_top hy (u + 2 ^ pop m y)
      rw [ho.congr (w' := u) (by rw [Nat.add_mod_right])] at r2
      have ne : dot (2 ^ m + y) u ≠ dot (2 ^ m + y) (u + 2 ^ pop m y) := by
        intro h4
        have h5 := (h.eq_iff _ _).1 h4
        have hp := Nat.two_pow_pos (pop m y)
        have h6 := Nat.div_add_mod u (2 ^ (pop m y + 1))
        have h7 := Nat.div_add_mod (u + 2 ^ pop m y) (2 ^ (pop m y + 1))
        rw [← h5] at h7
        have h8 : 2 ^ (pop m y + 1) ∣ 2 ^ pop m y := by
          have h9 := Nat.dvd_sub
            (Nat.dvd_mul_right (2 ^ (pop m y + 1)) ((u + 2 ^ pop m y) / 2 ^ (pop m y + 1)))
            (Nat.dvd_mul_right (2 ^ (pop m y + 1)) (u / 2 ^ (pop m y + 1)))
          have e : 2 ^ (pop m y + 1) * ((u + 2 ^ pop m y) / 2 ^ (pop m y + 1)) -
              2 ^ (pop m y + 1) * (u / 2 ^ (pop m y + 1)) = 2 ^ pop m y := by omega
          rwa [e] at h9
        have := Nat.le_of_dvd hp h8
        rw [Nat.pow_succ] at this; omega
      have l1 := dot_le (2 ^ m + y) u
      have l2 := dot_le (2 ^ m + y) (u + 2 ^ pop m y)
      have l3 := hw.le
      rw [hu] at r1 r2
      have split : ∀ x, x < 2 ^ m + 2 ^ m → x % 2 ^ m = w % 2 ^ m →
          x = w % 2 ^ m ∨ x = w % 2 ^ m + 2 ^ m := by
        intro x hx h4
        rcases Nat.lt_or_ge x (2 ^ m) with h5 | h5
        · left; rw [Nat.mod_eq_of_lt h5] at h4; exact h4
        · right; rw [Nat.mod_eq_sub_mod h5, Nat.mod_eq_of_lt (by omega)] at h4; omega
      have s1 := split _ (by omega) r1
      have s2 := split _ (by omega) r2
      have s3 := split w (by omega) rfl
      by_cases h4 : dot (2 ^ m + y) u = w
      · exact ⟨_, h4⟩
      · exact ⟨u + 2 ^ pop m y, by omega⟩

namespace A
variable {m : Nat}

/-- `a` is maximal: its row reaches every element whose digits contain those of `a`. -/
def Maximal (a : A m) : Prop := ∀ c : A m, (∀ i, a.val.testBit i = true → c.val.testBit i = true) →
  ∃ u, comp a u = c

/-- Number of zeros among the `m` digits. -/
def zeros (a : A m) : Nat := pop m (cmask m a.val)

theorem maximal_iff_full (a : A m) : Maximal a ↔ Full (cmask m a.val) := by
  have hsub : ∀ c : A m, (∀ i, a.val.testBit i = true → c.val.testBit i = true) ↔
      Sub (cmask m c.val) (cmask m a.val) := by
    intro c
    have big : ∀ {x i}, m ≤ i → x < 2 ^ m → x.testBit i = false := fun {x i} h1 h2 =>
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by omega) h1))
    constructor
    · intro h i hi
      rcases Nat.lt_or_ge i m with h1 | h1
      · rw [cmask_bit c.isLt h1] at hi
        rw [cmask_bit a.isLt h1]
        have := h i
        cases h2 : a.val.testBit i
        · rfl
        · rw [this h2] at hi; exact hi
      · rw [big h1 (cmask_lt _ _)] at hi; exact absurd hi (by simp)
    · intro h i hi
      rcases Nat.lt_or_ge i m with h1 | h1
      · have := h i
        rw [cmask_bit c.isLt h1, cmask_bit a.isLt h1, hi] at this
        cases h2 : c.val.testBit i
        · rw [h2] at this; exact absurd (this rfl) (by simp)
        · rfl
      · rw [big h1 a.isLt] at hi; exact absurd hi (by simp)
  have back : ∀ w, w < 2 ^ m → ∃ x : A m, cmask m x.val = w := by
    intro w hw
    refine ⟨⟨2 ^ m - 1 - w, by omega⟩, ?_⟩
    unfold cmask; show 2 ^ m - 1 - (2 ^ m - 1 - w) % 2 ^ m = w
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  constructor
  · intro h w hw
    have := hw.le; have := cmask_lt m a.val
    obtain ⟨c, hc⟩ := back w (by omega)
    obtain ⟨u, hu⟩ := h c ((hsub c).2 (by rw [hc]; exact hw))
    exact ⟨cmask m u.val, by rw [← cmask_comp, ← hc, ← hu]; rfl⟩
  · intro h c hc
    obtain ⟨u, hu⟩ := h _ ((hsub c).1 hc)
    obtain ⟨x, hx⟩ := back (u % 2 ^ m) (Nat.mod_lt _ (Nat.two_pow_pos m))
    refine ⟨x, ext_cmask ?_⟩
    show cmask m (laverComp m _ _) = _
    rw [cmask_comp, hx, ← hu]
    exact dot_congr (cmask_lt _ _) (Nat.mod_mod _ _)

/-- **Maximality is a statement about the period**: `a` is maximal exactly when its period is
two to the number of zeros of `a`. -/
theorem maximal_iff_per (a : A m) : Maximal a ↔ per m a.val = 2 ^ zeros a := by
  rw [maximal_iff_full, full_iff_ord m (cmask_lt _ _)]
  constructor
  · exact per_of_ord
  · intro h
    obtain ⟨o, ho⟩ := isOrd_exists (cmask m a.val)
    rw [per_of_ord ho] at h
    have : o = zeros a := (Nat.pow_right_inj (by omega)).1 h
    subst this; exact ho

/-- **Product law for a carry-free split.**  If `a + b = 2 ^ m - 1`, then the product of the two
periods divides `2 ^ m`, and it equals `2 ^ m` exactly when both masks are maximal. -/
theorem per_mul_per (a b : A m) (h : a.val + b.val + 1 = 2 ^ m) :
    per m a.val * per m b.val ∣ 2 ^ m ∧
      (per m a.val * per m b.val = 2 ^ m ↔ Maximal a ∧ Maximal b) := by
  have hz : zeros a + zeros b = m := by
    apply pop_compl
    have := a.isLt; have := b.isLt
    unfold cmask; rw [Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt]; omega
  have h1 := per_dvd_zeros m a.val
  have h2 := per_dvd_zeros m b.val
  have e : 2 ^ zeros a * 2 ^ zeros b = 2 ^ m := by rw [← Nat.pow_add, hz]
  refine ⟨Nat.dvd_trans (Nat.mul_dvd_mul h1 h2) ⟨1, by rw [Nat.mul_one]; exact e.symm⟩, ?_⟩
  rw [maximal_iff_per, maximal_iff_per]
  constructor
  · intro h3
    have l1 := Nat.le_of_dvd (Nat.two_pow_pos _) h1
    have l2 := Nat.le_of_dvd (Nat.two_pow_pos _) h2
    change per m a.val ≤ 2 ^ zeros a at l1
    change per m b.val ≤ 2 ^ zeros b at l2
    have p1 := per_pos m a.val; have p2 := per_pos m b.val
    have h3 := h3.trans e.symm
    constructor
    · apply Classical.byContradiction
      intro h4
      have : per m a.val * per m b.val < 2 ^ zeros a * 2 ^ zeros b :=
        Nat.mul_lt_mul_of_lt_of_le (by omega) l2 (Nat.two_pow_pos _)
      omega
    · apply Classical.byContradiction
      intro h4
      have : per m a.val * per m b.val < 2 ^ zeros a * 2 ^ zeros b :=
        Nat.mul_lt_mul_of_le_of_lt l1 (by omega) (Nat.two_pow_pos _)
      omega
  · rintro ⟨h3, h4⟩; rw [h3, h4, e]

/-- **Partition theorem**: for `i + j = m` the word `2 ^ m - 1` splits without carries into two
maximal masks with periods `2 ^ i` and `2 ^ j`. -/
theorem partition (i j : Nat) (h : i + j = m) : ∃ a b : A m, a.val + b.val + 1 = 2 ^ m ∧
    Maximal a ∧ Maximal b ∧ per m a.val = 2 ^ i ∧ per m b.val = 2 ^ j := by
  subst h
  obtain ⟨Z, W, h1, h2, h3, h4, h5⟩ := partition_lemma i j
  have ez : cmask (i + j) W = Z := by unfold cmask; rw [Nat.mod_eq_of_lt (by omega)]; omega
  have ew : cmask (i + j) Z = W := by unfold cmask; rw [Nat.mod_eq_of_lt (by omega)]; omega
  refine ⟨⟨W, by omega⟩, ⟨Z, by omega⟩, by show W + Z + 1 = _; omega, ?_, ?_, ?_, ?_⟩
  · rw [maximal_iff_full]; show Full (cmask _ W); rw [ez]; exact h2
  · rw [maximal_iff_full]; show Full (cmask _ Z); rw [ew]; exact h3
  · exact per_of_ord (by show IsOrd (cmask _ W) i; rw [ez]; exact h4)
  · exact per_of_ord (by show IsOrd (cmask _ Z) j; rw [ew]; exact h5)

end A
end LaverTablesTower
