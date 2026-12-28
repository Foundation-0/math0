import LaverTablesTower.Idempotent

/-!
# Constant-free formulas in the language `{*}`, read in any algebra of masks

Section `Formulas` contains only one binary operation, equality, connectives and quantifiers over
elements.  `Reading` lists the few facts the proofs need.  The finite tables `A_m` and the inverse
limit both satisfy them, so every formula is evaluated once and has the same meaning in both.
-/
namespace LaverTablesTower

section Formulas
variable {T : Type} (op : T → T → T)

/-- `c = a ∘ b`. -/
def IsComp (c a b : T) : Prop := ∀ x, op c x = op a (op b x)
/-- Left identities. -/
def IsId (e : T) : Prop := ∀ x, op e x = x
/-- Nonidentity idempotents of the composition. -/
def IsNum (e : T) : Prop := IsComp op e e e ∧ ¬ IsId op e
/-- `e ∘ x = e ∘ y`. -/
def Same (e x y : T) : Prop := ∃ c, IsComp op c e x ∧ IsComp op c e y
/-- Order of idempotents. -/
def Le (e f : T) : Prop := IsComp op e e f
/-- Strict order of idempotents. -/
def Lt (e f : T) : Prop := Le op e f ∧ e ≠ f
/-- `f` is the next idempotent after `e`; the identity is allowed as `f`. -/
def Next (e f : T) : Prop :=
  IsComp op f f f ∧ Lt op e f ∧ ∀ g, IsComp op g g g → Lt op e g → Le op f g
/-- The same formula, but with `f` restricted to nonidentity idempotents. -/
def NextNum (e f : T) : Prop :=
  IsNum op f ∧ Lt op e f ∧ ∀ g, IsNum op g → Lt op e g → Le op f g
/-- The binary digit of `x` at the position coded by `e` is `1`. -/
def Digit (e x : T) : Prop := ∀ f, Next op e f → ∃ c, IsComp op c e x ∧ IsComp op c f x
/-- The digit formula built on `NextNum`. -/
def DigitNum (e x : T) : Prop := ∀ f, NextNum op e f → ∃ c, IsComp op c e x ∧ IsComp op c f x
/-- `e` divides `x`: `x` vanishes modulo the power of two coded by `e`. -/
def Divides (e x : T) : Prop := IsComp op e e x
/-- Below position `k`, every digit pattern containing that of `a` occurs as `a ∘ u`. -/
def MaxMask (k a : T) : Prop := ∀ c, (∀ n, IsNum op n → Lt op n k → Digit op n a → Digit op n c) →
  ∃ u d, IsComp op d a u ∧ Same op k d c
/-- Below position `k`, the row of `a` has the period coded by `i`. -/
def Period (k a i : T) : Prop := ∀ u v,
  (∃ p q, IsComp op p a u ∧ IsComp op q a v ∧ Same op k p q) ↔ Same op i u v
/-- Addition of positions: a carry-free split of `k` digits into two maximal masks. -/
def Add (i j k : T) : Prop := ∃ a b,
  (∀ n, IsNum op n → Lt op n k → (Digit op n a ↔ ¬ Digit op n b)) ∧
  MaxMask op k a ∧ MaxMask op k b ∧ Period op k a i ∧ Period op k b j
end Formulas

/-- Two entries of a row agree exactly when their columns agree modulo the period. -/
theorem IsOrd.eq_iff {z o : Nat} (ho : IsOrd z o) (u v : Nat) :
    dot z u = dot z v ↔ u % 2 ^ o = v % 2 ^ o := by
  constructor
  · intro h
    have step : ∀ t u v, dot z u = dot z v → t ≤ u → t ≤ v →
        dot z (u - t) = dot z (v - t) := by
      intro t u v h h1 h2
      apply dot_down t
      rw [Nat.sub_add_cancel h1, Nat.sub_add_cancel h2]; exact h
    have half : ∀ u v, dot z u = dot z v → u % 2 ^ o ≤ v % 2 ^ o := by
      intro u v h
      rw [ho.congr (w := u) (w' := u % 2 ^ o) (Nat.mod_mod _ _).symm,
        ho.congr (w := v) (w' := v % 2 ^ o) (Nat.mod_mod _ _).symm] at h
      rcases Nat.lt_or_ge (v % 2 ^ o) (u % 2 ^ o) with h1 | h1
      · exfalso
        have h2 := step (v % 2 ^ o) _ _ h (by omega) (Nat.le_refl _)
        rw [Nat.sub_self, dot_zero, ho.zero_iff] at h2
        have h3 := Nat.le_of_dvd (by omega) h2
        have := Nat.mod_lt u (Nat.two_pow_pos o)
        omega
      · exact h1
    exact Nat.le_antisymm (half _ _ h) (half _ _ h.symm)
  · intro h; exact ho.congr h

/-- What the proofs use.  `W k` says that width `k` is available, `cm x k` is the complement
mask of `x` in `k` digits, and `code k` is the element `-2 ^ k`. -/
structure Reading (T : Type) (op : T → T → T) where
  W : Nat → Prop
  cm : T → Nat → Nat
  code : Nat → T
  comp : T → T → T
  down : ∀ {j k}, j ≤ k → W k → W j
  isComp : ∀ {c a b}, IsComp op c a b ↔ c = comp a b
  ext : ∀ {x y}, (∀ k, W k → cm x k = cm y k) → x = y
  lt : ∀ x {k}, W k → cm x k < 2 ^ k
  mod : ∀ x {j k}, j ≤ k → W k → cm x k % 2 ^ j = cm x j
  comp_cm : ∀ a b {k}, W k → cm (comp a b) k = dot (cm a k) (cm b k)
  code_cm : ∀ {j k}, W j → W k → cm (code j) k = 2 ^ min j k - 1
  surj : ∀ {w k}, W k → w < 2 ^ k → ∃ x, cm x k = w
  idem : ∀ {e}, IsComp op e e e → (∃ k, W k ∧ e = code k) ∨ IsId op e

namespace Reading
variable {T : Type} {op : T → T → T} (R : Reading T op)
include R

theorem code_comp {k n : Nat} (hk : R.W k) (hn : R.W n) (x : T) :
    R.cm (R.comp (R.code k) x) n = R.cm x (min k n) := by
  rw [R.comp_cm _ _ hn, R.code_cm hk hn, full_dot, R.mod x (Nat.min_le_right _ _) hn]

theorem width_max {j k : Nat} (hj : R.W j) (hk : R.W k) : R.W (max j k) := by
  rcases Nat.le_total j k with h | h
  · rw [Nat.max_eq_right h]; exact hk
  · rw [Nat.max_eq_left h]; exact hj

theorem code_inj {j k : Nat} (hj : R.W j) (hk : R.W k) (h : R.code j = R.code k) : j = k := by
  have hm := R.width_max hj hk
  have h1 := congrArg (fun t => R.cm t (max j k)) h
  simp only [R.code_cm hj hm, R.code_cm hk hm] at h1
  have := pow_sub_inj h1
  omega

/-- Composition with a code truncates. -/
theorem same_iff {k : Nat} (hk : R.W k) (x y : T) :
    Same op (R.code k) x y ↔ R.cm x k = R.cm y k := by
  constructor
  · rintro ⟨c, h1, h2⟩
    rw [R.isComp] at h1 h2
    have := R.code_comp hk hk x
    rw [← h1, h2, R.code_comp hk hk, Nat.min_self] at this
    exact this.symm
  · intro h
    refine ⟨R.comp (R.code k) x, R.isComp.2 rfl, R.isComp.2 (R.ext fun n hn => ?_)⟩
    rw [R.code_comp hk hn, R.code_comp hk hn, ← R.mod x (Nat.min_le_left k n) hk, h,
      R.mod y (Nat.min_le_left k n) hk]

/-- **Order of the codes.** -/
theorem le_iff {j k : Nat} (hj : R.W j) (hk : R.W k) :
    Le op (R.code j) (R.code k) ↔ j ≤ k := by
  unfold Le
  rw [R.isComp]
  have hm := R.width_max hj hk
  constructor
  · intro h
    have h1 := congrArg (fun t => R.cm t (max j k)) h
    simp only [R.code_comp hj hm, R.code_cm hj hm, R.code_cm hk (R.down (Nat.min_le_right _ _) hm)]
      at h1
    have := pow_sub_inj h1
    omega
  · intro h; apply R.ext; intro n hn
    rw [R.code_comp hj hn, R.code_cm hj hn, R.code_cm hk (R.down (Nat.min_le_right _ _) hn)]
    congr 2; omega

theorem lt_iff {j k : Nat} (hj : R.W j) (hk : R.W k) :
    Lt op (R.code j) (R.code k) ↔ j < k := by
  unfold Lt
  rw [R.le_iff hj hk]
  constructor
  · rintro ⟨h1, h2⟩
    have : j ≠ k := fun h => h2 (by rw [h])
    omega
  · intro h; exact ⟨by omega, fun h1 => by have := R.code_inj hj hk h1; omega⟩

theorem code_idem {k : Nat} (hk : R.W k) : IsComp op (R.code k) (R.code k) (R.code k) :=
  (R.le_iff hk hk).2 (Nat.le_refl _)

theorem code_not_id {j k : Nat} (h : j < k) (hk : R.W k) : ¬ IsId op (R.code j) := by
  intro h1
  have hj := R.down (Nat.le_of_lt h) hk
  have h2 : IsComp op (R.code k) (R.code j) (R.code k) := fun x => (h1 _).symm
  rw [R.isComp] at h2
  have h3 := congrArg (fun t => R.cm t k) h2
  simp only [R.code_comp hj hk, R.code_cm hk hk, R.code_cm hk (R.down (Nat.min_le_right _ _) hk)]
    at h3
  have := pow_sub_inj h3
  omega

theorem isNum_code {j k : Nat} (h : j < k) (hk : R.W k) : IsNum op (R.code j) :=
  ⟨R.code_idem (R.down (Nat.le_of_lt h) hk), R.code_not_id h hk⟩

theorem isNum_exists {e : T} (h : IsNum op e) : ∃ k, R.W k ∧ e = R.code k :=
  (R.idem h.1).resolve_right h.2

/-- **Successor of a position.** -/
theorem next_iff {k : Nat} (hk : R.W (k + 1)) (f : T) :
    Next op (R.code k) f ↔ f = R.code (k + 1) := by
  have hk0 := R.down (Nat.le_succ k) hk
  constructor
  · rintro ⟨h1, h2, h3⟩
    have h4 := h3 _ (R.code_idem hk) ((R.lt_iff hk0 hk).2 (by omega))
    rcases R.idem h1 with ⟨j, hj, rfl⟩ | hid
    · rw [R.lt_iff hk0 hj] at h2
      rw [R.le_iff hj hk] at h4
      have : j = k + 1 := by omega
      rw [this]
    · -- the identity below `code (k + 1)` would be `code (k + 1)` itself
      have h5 : IsComp op f (R.code (k + 1)) (R.code (k + 1)) := by
        intro x
        have h6 : ∀ y, op (R.code (k + 1)) y = y := by
          intro y; have := h4 y; rw [hid, hid] at this; exact this.symm
        rw [h6, h6, hid]
      rw [R.isComp] at h5
      rw [h5, ← R.isComp.1 (R.code_idem hk)]
  · rintro rfl
    refine ⟨R.code_idem hk, (R.lt_iff hk0 hk).2 (by omega), ?_⟩
    intro g hg h
    rcases R.idem hg with ⟨j, hj, rfl⟩ | hid
    · rw [R.lt_iff hk0 hj] at h; rw [R.le_iff hk hj]; omega
    · intro x; rw [hid]

/-- **Binary digits**: the formula `Digit` reads digit `k` of `x`. -/
theorem digit_iff {k n : Nat} (h : k < n) (hn : R.W n) (x : T) :
    Digit op (R.code k) x ↔ (R.cm x n).testBit k = false := by
  have hk1 := R.down (show k + 1 ≤ n by omega) hn
  have hk := R.down (Nat.le_succ k) hk1
  have hp := Nat.two_pow_pos k
  have a1 := R.mod x (j := k) (k := k + 1) (by omega) hk1
  have a2 := R.lt x hk1
  have a3 : (R.cm x n).testBit k = (R.cm x (k + 1)).testBit k := by
    rw [← R.mod x (show k + 1 ≤ n by omega) hn, Nat.testBit_mod_two_pow]; simp
  have key : (R.cm x (k + 1)).testBit k = false ↔ R.cm x (k + 1) = R.cm x k := by
    rw [← Bool.not_eq_true, bit_iff, Nat.mod_eq_of_lt a2, ← a1]
    constructor
    · intro h1; rw [Nat.mod_eq_of_lt (by omega)]
    · intro h1
      have := Nat.mod_lt (R.cm x (k + 1)) hp
      rw [← h1] at this; omega
  rw [a3, key]
  constructor
  · intro h1
    obtain ⟨c, h2, h3⟩ := h1 _ ((R.next_iff hk1 _).2 rfl)
    rw [R.isComp] at h2 h3
    have e1 := R.code_comp hk hk1 x
    have e2 := R.code_comp hk1 hk1 x
    rw [← h2, Nat.min_eq_left (by omega)] at e1
    rw [← h3, Nat.min_self] at e2
    rw [← e1, ← e2]
  · intro h1 f hf
    rw [R.next_iff hk1] at hf; subst hf
    refine ⟨R.comp (R.code k) x, R.isComp.2 rfl, R.isComp.2 (R.ext fun i hi => ?_)⟩
    rw [R.code_comp hk hi, R.code_comp hk1 hi]
    rcases Nat.lt_or_ge k i with h2 | h2
    · rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega), h1]
    · rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)]

/-- **Divisibility** by `2 ^ k`. -/
theorem divides_iff {k : Nat} (hk : R.W k) (x : T) :
    Divides op (R.code k) x ↔ R.cm x k = 2 ^ k - 1 := by
  unfold Divides
  rw [R.isComp]
  constructor
  · intro h
    have h1 := congrArg (fun t => R.cm t k) h
    simp only [R.code_comp hk hk, R.code_cm hk hk, Nat.min_self] at h1
    exact h1.symm
  · intro h; apply R.ext; intro n hn
    rw [R.code_comp hk hn, R.code_cm hk hn, ← R.mod x (Nat.min_le_left k n) hk, h]
    obtain ⟨t, ht⟩ : ∃ t, k = min k n + t := ⟨k - min k n, by omega⟩
    have hp := Nat.two_pow_pos (min k n)
    generalize min k n = i at *
    subst ht
    rw [big_index, mul_add_mod_low (by omega)]

/-- Elements are determined by their digits. -/
theorem ext_digit {x y : T}
    (h : ∀ k, R.W (k + 1) → (Digit op (R.code k) x ↔ Digit op (R.code k) y)) : x = y := by
  apply R.ext; intro n hn
  apply Nat.eq_of_testBit_eq
  intro i
  rcases Nat.lt_or_ge i n with h1 | h1
  · have := h i (R.down h1 hn)
    rw [R.digit_iff h1 hn, R.digit_iff h1 hn] at this
    revert this
    cases (R.cm x n).testBit i <;> cases (R.cm y n).testBit i <;> simp
  · have hp : 2 ^ n ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) h1
    have a := R.lt x hn; have b := R.lt y hn
    rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]

/-! ### Maximal masks, periods and addition -/

theorem below {k : Nat} (hk : R.W k) (P : T → Prop) :
    (∀ n, IsNum op n → Lt op n (R.code k) → P n) ↔ ∀ i, i < k → P (R.code i) := by
  constructor
  · intro h i hi
    exact h _ (R.isNum_code hi hk) ((R.lt_iff (R.down (Nat.le_of_lt hi) hk) hk).2 hi)
  · intro h n hn hlt
    obtain ⟨i, hi, rfl⟩ := R.isNum_exists hn
    exact h i ((R.lt_iff hi hk).1 hlt)

theorem maxMask_iff {k : Nat} (hk : R.W k) (a : T) :
    MaxMask op (R.code k) a ↔ Full (R.cm a k) := by
  have hsub : ∀ c : T, (∀ n, IsNum op n → Lt op n (R.code k) → Digit op n a → Digit op n c) ↔
      Sub (R.cm c k) (R.cm a k) := by
    intro c
    rw [R.below hk fun n => Digit op n a → Digit op n c]
    constructor
    · intro h i hi
      have hik : i < k := by
        rcases Nat.lt_or_ge i k with h1 | h1
        · exact h1
        · have hp : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) h1
          have b := R.lt c hk
          rw [Nat.testBit_lt_two_pow (by omega)] at hi; exact absurd hi (by simp)
      apply Classical.byContradiction
      intro h1
      have h2 := h i hik ((R.digit_iff hik hk a).2 (by simpa using h1))
      rw [R.digit_iff hik hk, hi] at h2
      exact absurd h2 (by simp)
    · intro h i hi h1
      rw [R.digit_iff hi hk] at h1 ⊢
      apply Classical.byContradiction
      intro h2
      have := h i (by simpa using h2)
      rw [h1] at this; exact absurd this (by simp)
  constructor
  · intro h w hw
    have hl := hw.le
    obtain ⟨c, hc⟩ := R.surj (w := w) hk (by have := R.lt a hk; omega)
    obtain ⟨u, d, h1, h2⟩ := h c ((hsub c).2 (by rw [hc]; exact hw))
    rw [R.isComp] at h1; subst h1
    rw [R.same_iff hk, R.comp_cm _ _ hk, hc] at h2
    exact ⟨_, h2⟩
  · intro h c hc
    obtain ⟨u, hu⟩ := h _ ((hsub c).1 hc)
    obtain ⟨x, hx⟩ := R.surj (w := u % 2 ^ k) hk (Nat.mod_lt _ (Nat.two_pow_pos k))
    refine ⟨x, _, R.isComp.2 rfl, ?_⟩
    rw [R.same_iff hk, R.comp_cm _ _ hk, hx, ← hu]
    exact dot_congr (R.lt a hk) (Nat.mod_mod _ _)

theorem period_iff {k i : Nat} (hk : R.W k) (hi : R.W i) (a : T) :
    Period op (R.code k) a (R.code i) ↔ IsOrd (R.cm a k) i := by
  obtain ⟨o, ho⟩ := isOrd_exists (R.cm a k)
  have hok := isOrd_le ho (R.lt a hk)
  have hoW := R.down hok hk
  have red : ∀ u v : T, (∃ p q, IsComp op p a u ∧ IsComp op q a v ∧ Same op (R.code k) p q) ↔
      R.cm u o = R.cm v o := by
    intro u v
    have h0 : dot (R.cm a k) (R.cm u k) = dot (R.cm a k) (R.cm v k) ↔ R.cm u o = R.cm v o := by
      rw [ho.eq_iff, R.mod u hok hk, R.mod v hok hk]
    rw [← h0]
    constructor
    · rintro ⟨p, q, h1, h2, h3⟩
      rw [R.isComp] at h1 h2; subst h1 h2
      rw [R.same_iff hk, R.comp_cm _ _ hk, R.comp_cm _ _ hk] at h3; exact h3
    · intro h
      exact ⟨_, _, R.isComp.2 rfl, R.isComp.2 rfl, by
        rw [R.same_iff hk, R.comp_cm _ _ hk, R.comp_cm _ _ hk]; exact h⟩
  constructor
  · intro h
    have h1 : ∀ u v : T, R.cm u o = R.cm v o ↔ R.cm u i = R.cm v i := by
      intro u v; rw [← red, h u v, R.same_iff hi]
    have le_of : ∀ {p q : Nat}, R.W p → R.W q →
        (∀ u v : T, R.cm u p = R.cm v p → R.cm u q = R.cm v q) → q ≤ p := by
      intro p q hp hq h2
      rcases Nat.lt_or_ge p q with h3 | h3
      · exfalso
        have h4 := h2 (R.code p) (R.code q) (by
          rw [R.code_cm hp hp, R.code_cm hq hp]; congr 2; omega)
        rw [R.code_cm hp hq, R.code_cm hq hq] at h4
        have := pow_sub_inj h4; omega
      · exact h3
    have : i = o := Nat.le_antisymm (le_of hoW hi fun u v => (h1 u v).1)
      (le_of hi hoW fun u v => (h1 u v).2)
    rw [this]; exact ho
  · intro h u v
    have := ho.unique h
    subst this
    rw [red, R.same_iff hi]

/-- The first clause of `Add` says that the two masks are complementary. -/
theorem compl_iff {k : Nat} (hk : R.W k) (a b : T) :
    (∀ n, IsNum op n → Lt op n (R.code k) → (Digit op n a ↔ ¬ Digit op n b)) ↔
      R.cm a k + R.cm b k + 1 = 2 ^ k := by
  have ha := R.lt a hk; have hb := R.lt b hk
  have e : R.cm a k + R.cm b k + 1 = 2 ^ k ↔ R.cm a k = 2 ^ k - (R.cm b k + 1) := by omega
  rw [e, R.below hk fun n => (Digit op n a ↔ ¬ Digit op n b)]
  have dig : ∀ i, i < k → ((Digit op (R.code i) a ↔ ¬ Digit op (R.code i) b) ↔
      (R.cm a k).testBit i = !(R.cm b k).testBit i) := by
    intro i hi
    rw [R.digit_iff hi hk, R.digit_iff hi hk]
    cases (R.cm a k).testBit i <;> cases (R.cm b k).testBit i <;> simp
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_two_pow_sub_succ hb]
    rcases Nat.lt_or_ge i k with h1 | h1
    · rw [(dig i h1).1 (h i h1)]; simp [h1]
    · have hq : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) h1
      rw [Nat.testBit_lt_two_pow (by omega)]; simp; omega
  · intro h i hi
    rw [dig i hi, h, Nat.testBit_two_pow_sub_succ hb]; simp [hi]

/-- **Addition of positions** is defined by the constant-free formula `Add`, for all positions
whose codes exist. -/
theorem add_iff {i j k : Nat} (hi : R.W i) (hj : R.W j) (hk : R.W k) :
    Add op (R.code i) (R.code j) (R.code k) ↔ i + j = k := by
  constructor
  · rintro ⟨a, b, h1, h2, h3, h4, h5⟩
    exact partition_sound ((R.compl_iff hk a b).1 h1) ((R.maxMask_iff hk _).1 h2)
      ((R.maxMask_iff hk _).1 h3) ((R.period_iff hk hi _).1 h4) ((R.period_iff hk hj _).1 h5)
  · intro h
    obtain ⟨Z, V, h1, h2, h3, h4, h5⟩ := partition_lemma i j
    rw [h] at h1
    obtain ⟨a, ha⟩ := R.surj (w := Z) hk (by omega)
    obtain ⟨b, hb⟩ := R.surj (w := V) hk (by omega)
    refine ⟨a, b, (R.compl_iff hk a b).2 (by rw [ha, hb]; exact h1), ?_, ?_, ?_, ?_⟩
    · rw [R.maxMask_iff hk, ha]; exact h2
    · rw [R.maxMask_iff hk, hb]; exact h3
    · rw [R.period_iff hk hi, ha]; exact h4
    · rw [R.period_iff hk hj, hb]; exact h5

/-! ### Rigidity -/

/-- **Rigidity**: every automorphism is the identity. -/
theorem rigid (s t : T → T) (hst : ∀ x, s (t x) = x) (hts : ∀ x, t (s x) = x)
    (hom : ∀ x y, s (op x y) = op (s x) (s y)) : ∀ x, s x = x := by
  have inj : ∀ {x y}, s x = s y → x = y := fun {x y} h => by rw [← hts x, h, hts]
  have hc : ∀ c a b, IsComp op (s c) (s a) (s b) ↔ IsComp op c a b := by
    intro c a b
    constructor
    · intro h x; apply inj; rw [hom, hom, hom]; exact h _
    · intro h x; rw [← hst x, ← hom, ← hom, ← hom, h]
  have hid : ∀ e, IsId op (s e) ↔ IsId op e := by
    intro e
    constructor
    · intro h y; apply inj; rw [hom]; exact h _
    · intro h y; rw [← hst y, ← hom, h]
  have hn : ∀ e, IsNum op (s e) ↔ IsNum op e := by
    intro e; unfold IsNum; rw [hc, hid]
  have num : ∀ {k}, R.W (k + 1) → IsNum op (R.code k) :=
    fun h => R.isNum_code (Nat.lt_succ_self _) h
  have fixed : ∀ k, R.W (k + 1) → s (R.code k) = R.code k := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk
      have hk0 := R.down (Nat.le_succ k) hk
      obtain ⟨j, hjW, hj⟩ := R.isNum_exists ((hn _).2 (num hk))
      have h1 : IsNum op (t (R.code k)) := by rw [← hn, hst]; exact num hk
      obtain ⟨l, hlW, hl⟩ := R.isNum_exists h1
      have hl2 : s (R.code l) = R.code k := by rw [← hl, hst]
      have h2 : ¬ j < k := by
        intro h
        have := R.code_inj hjW hk0 (inj ((ih j h (R.down (by omega) hk)).trans hj.symm))
        omega
      have h3 : ¬ l < k := by
        intro h
        have := R.code_inj hlW hk0 ((ih l h (R.down (by omega) hk)).symm.trans hl2)
        omega
      have h4 : j ≤ k := by
        have h5 : Le op (s (R.code k)) (s (R.code l)) :=
          (hc _ _ _).2 ((R.le_iff hk0 hlW).2 (by omega))
        rw [hj, hl2] at h5
        exact (R.le_iff hjW hk0).1 h5
      have : j = k := by omega
      rw [hj, this]
  have hnext : ∀ e f, Next op (s e) (s f) ↔ Next op e f := by
    intro e f
    have hlt : ∀ a b, Lt op (s a) (s b) ↔ Lt op a b := by
      intro a b; unfold Lt Le
      rw [hc]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => h2 (by rw [h])⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => h2 (inj h)⟩
    unfold Next
    rw [hc, hlt]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, fun g h4 h5 => (hc _ _ _).1 (h3 (s g) ((hc _ _ _).2 h4) ((hlt _ _).2 h5))⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h1, h2, fun g h4 h5 => ?_⟩
      rw [← hst g] at h4 h5 ⊢
      exact (hc _ _ _).2 (h3 _ ((hc _ _ _).1 h4) ((hlt _ _).1 h5))
  have hdig : ∀ e x, Digit op (s e) (s x) ↔ Digit op e x := by
    intro e x
    constructor
    · intro h f hf
      obtain ⟨c, h2, h3⟩ := h _ ((hnext _ _).2 hf)
      rw [← hst c] at h2 h3
      exact ⟨t c, (hc _ _ _).1 h2, (hc _ _ _).1 h3⟩
    · intro h f hf
      rw [← hst f] at hf ⊢
      obtain ⟨c, h2, h3⟩ := h _ ((hnext _ _).1 hf)
      exact ⟨s c, (hc _ _ _).2 h2, (hc _ _ _).2 h3⟩
  intro x
  apply R.ext_digit
  intro k hk
  have := hdig (R.code k) x
  rwa [fixed k hk] at this

end Reading
end LaverTablesTower
