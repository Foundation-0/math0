import LaverInverseLimit.Limit

/-!
# Constant-free definitions in the language `{*}`

Every predicate in the section `Formulas` is built from one binary operation, equality,
connectives and quantifiers over elements.
-/
namespace LaverInverseLimit

section Formulas
variable {T : Type} (op : T → T → T)

/-- `c = a ∘ b`. -/
def IsComp (c a b : T) : Prop := ∀ x, op c x = op a (op b x)
/-- Nonidentity idempotents of the composition. -/
def IsNum (e : T) : Prop := IsComp op e e e ∧ ¬ ∀ y, op e y = y
/-- `e ∘ x = e ∘ y`. -/
def Same (e x y : T) : Prop := ∃ c, IsComp op c e x ∧ IsComp op c e y
def Le (e f : T) : Prop := IsComp op e e f
def Lt (e f : T) : Prop := Le op e f ∧ e ≠ f
def Next (e f : T) : Prop :=
  IsNum op f ∧ Lt op e f ∧ ∀ g, IsNum op g → Lt op e g → Le op f g
/-- Membership of a number code in a set code. -/
def Mem (e x : T) : Prop := ∀ f, Next op e f → ∃ c, IsComp op c e x ∧ IsComp op c f x
def MaxMask (k a : T) : Prop := ∀ c, (∀ n, IsNum op n → Lt op n k → Mem op n a → Mem op n c) →
  ∃ u d, IsComp op d a u ∧ Same op k d c
def Period (k a i : T) : Prop := ∀ u v,
  (∃ p q, IsComp op p a u ∧ IsComp op q a v ∧ Same op k p q) ↔ Same op i u v
/-- Addition of number codes. -/
def Add (i j k : T) : Prop := ∃ a b,
  (∀ n, IsNum op n → Lt op n k → (Mem op n a ↔ ¬ Mem op n b)) ∧
  MaxMask op k a ∧ MaxMask op k b ∧ Period op k a i ∧ Period op k b j
end Formulas

namespace Lim

theorem isComp_iff (c a b : Lim) : IsComp mul c a b ↔ c = comp a b := by
  constructor
  · intro h; apply faithful; intro x; rw [h x, comp_mul]
  · intro h x; rw [h, comp_mul]

/-- Classification of the number codes. -/
theorem isNum_iff (e : Lim) : IsNum mul e ↔ ∃ k, e = code k := by
  unfold IsNum
  rw [isComp_iff]
  constructor
  · rintro ⟨h, hne⟩
    have hz : ∀ m, dot (e.cm m) (e.cm m) = e.cm m := by
      intro m; rw [← comp_cm, ← h]
    -- some coordinate is not the identity
    have ⟨m0, hm0⟩ : ∃ m, e.cm m ≠ 2 ^ m - 1 := by
      apply Classical.byContradiction
      intro hall
      apply hne
      intro y
      apply Lim.ext; funext m
      have h1 : e.cm m = 2 ^ m - 1 := Classical.byContradiction fun h2 => hall ⟨m, h2⟩
      have h2 : e.val m = 0 := by rw [val_eq, h1]; omega
      show laverMul m (e.val m) (y.val m) = y.val m
      rw [h2, laverMul_zero_left, Nat.mod_eq_of_lt (y.lt m)]
    obtain ⟨k, hk, hk2⟩ := idem_mask m0 (e.cm_lt m0) (hz m0)
    have hkm : k < m0 := by
      rcases Nat.lt_or_ge k m0 with h1 | h1
      · exact h1
      · have : k = m0 := by omega
        rw [this] at hk2; exact absurd hk2 hm0
    have hkp := Nat.two_pow_pos k
    have up : ∀ d, e.cm (m0 + d) = 2 ^ k - 1 := by
      intro d
      induction d with
      | zero => exact hk2
      | succ d ih =>
        obtain ⟨k', hk', h2⟩ := idem_mask (m0 + d + 1) (e.cm_lt _) (hz _)
        have h3 := e.cm_coh (m0 + d)
        rw [ih, h2] at h3
        have hk'p := Nat.two_pow_pos k'
        show e.cm (m0 + d + 1) = _
        rw [h2]
        rcases Nat.lt_or_ge k' (m0 + d) with h4 | h4
        · have := (Nat.pow_lt_pow_iff_right (a := 2) (by omega)).2 h4
          rw [Nat.mod_eq_of_lt (by omega)] at h3; exact h3
        · exfalso
          obtain ⟨t, rfl⟩ : ∃ t, k' = m0 + d + t := ⟨k' - (m0 + d), by omega⟩
          rw [big_index, mul_add_mod' (by have := Nat.two_pow_pos (m0 + d); omega)] at h3
          have := pow_sub_inj h3
          omega
    refine ⟨k, ext_cm ?_⟩
    intro m
    rw [code_cm]
    rw [← e.cm_mod (show m ≤ m0 + m by omega), up]
    rcases Nat.le_total k m with h1 | h1
    · have : 2 ^ k ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) h1
      rw [Nat.min_eq_left h1, Nat.mod_eq_of_lt (by omega)]
    · obtain ⟨t, rfl⟩ : ∃ t, k = m + t := ⟨k - m, by omega⟩
      rw [Nat.min_eq_right h1, big_index, mul_add_mod' (by have := Nat.two_pow_pos m; omega)]
  · rintro ⟨k, rfl⟩
    constructor
    · apply ext_cm; intro m; rw [code_comp_cm, code_cm, code_cm]; congr 2; omega
    · intro h
      have h1 : code k = ofNat 0 := by
        apply faithful
        intro x; rw [h x]
        apply Lim.ext; funext m
        show x.val m = laverMul m (0 % 2 ^ m) (x.val m)
        rw [Nat.zero_mod, laverMul_zero_left, Nat.mod_eq_of_lt (x.lt m)]
      have h2 := congrArg (fun t => t.cm (k + 1)) h1
      simp only [code_cm] at h2
      have h3 : (ofNat 0).cm (k + 1) = 2 ^ (k + 1) - 1 := by
        show 2 ^ (k + 1) - 1 - 0 % 2 ^ (k + 1) = _
        rw [Nat.zero_mod, Nat.sub_zero]
      rw [h3] at h2
      have := pow_sub_inj h2
      omega

theorem isNum_code (k : Nat) : IsNum mul (code k) := (isNum_iff _).2 ⟨k, rfl⟩

theorem same_iff (k : Nat) (x y : Lim) : Same mul (code k) x y ↔ x.cm k = y.cm k := by
  constructor
  · rintro ⟨c, h1, h2⟩
    rw [isComp_iff] at h1 h2
    have := code_comp_cm k x k
    rw [← h1, h2, code_comp_cm, Nat.min_self] at this
    exact this.symm
  · intro h
    refine ⟨comp (code k) x, (isComp_iff _ _ _).2 rfl, (isComp_iff _ _ _).2 (ext_cm ?_)⟩
    intro m
    rw [code_comp_cm, code_comp_cm, ← x.cm_mod (Nat.min_le_left k m), h, y.cm_mod
      (Nat.min_le_left k m)]

/-- The order of the number sort. -/
theorem le_iff (j k : Nat) : Le mul (code j) (code k) ↔ j ≤ k := by
  unfold Le
  rw [isComp_iff]
  constructor
  · intro h
    have h1 := congrArg (fun t => t.cm (j + k)) h
    simp only [code_comp_cm, code_cm] at h1
    have := pow_sub_inj h1; omega
  · intro h; apply ext_cm; intro m
    rw [code_comp_cm, code_cm, code_cm]; congr 2; omega

theorem lt_iff (j k : Nat) : Lt mul (code j) (code k) ↔ j < k := by
  unfold Lt
  rw [le_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have : j ≠ k := fun h => h2 (by rw [h])
    omega
  · intro h; exact ⟨by omega, fun h1 => by have := code_inj h1; omega⟩

/-- Successor. -/
theorem next_iff (k : Nat) (f : Lim) : Next mul (code k) f ↔ f = code (k + 1) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨j, rfl⟩ := (isNum_iff _).1 h1
    rw [lt_iff] at h2
    have := (le_iff _ _).1 (h3 (code (k + 1)) (isNum_code _) ((lt_iff _ _).2 (by omega)))
    have : j = k + 1 := by omega
    rw [this]
  · rintro rfl
    refine ⟨isNum_code _, (lt_iff _ _).2 (by omega), ?_⟩
    intro g hg h
    obtain ⟨j, rfl⟩ := (isNum_iff _).1 hg
    rw [lt_iff] at h; rw [le_iff]; omega

theorem val_bit (x : Lim) {k m : Nat} (h : k < m) : (x.val m).testBit k = (x.val (k + 1)).testBit k := by
  rw [← x.val_mod (show k + 1 ≤ m by omega), Nat.testBit_mod_two_pow]; simp

/-- Membership is the binary digit. -/
theorem mem_iff (k : Nat) (x : Lim) : Mem mul (code k) x ↔ (x.val (k + 1)).testBit k = true := by
  have hp := Nat.two_pow_pos k
  have a1 := x.cm_coh k
  have a2 := x.lt (k + 1)
  have key : (x.val (k + 1)).testBit k = true ↔ x.cm (k + 1) = x.cm k := by
    rw [bit_iff, Nat.mod_eq_of_lt a2, ← a1]
    unfold cm
    rw [Nat.pow_succ] at *
    constructor
    · intro h; rw [Nat.mod_eq_of_lt (by omega)]
    · intro h
      have := Nat.mod_lt (2 ^ k * 2 - 1 - x.val (k + 1)) hp
      omega
  rw [key]
  constructor
  · intro h
    obtain ⟨c, h1, h2⟩ := h _ ((next_iff _ _).2 rfl)
    rw [isComp_iff] at h1 h2
    have e1 := code_comp_cm k x (k + 1)
    have e2 := code_comp_cm (k + 1) x (k + 1)
    rw [← h1, Nat.min_eq_left (by omega)] at e1
    rw [← h2, Nat.min_self] at e2
    rw [← e1, ← e2]
  · intro h f hf
    rw [next_iff] at hf; subst hf
    refine ⟨comp (code k) x, (isComp_iff _ _ _).2 rfl, (isComp_iff _ _ _).2 (ext_cm ?_)⟩
    intro m
    rw [code_comp_cm, code_comp_cm]
    rcases Nat.lt_or_ge k m with h1 | h1
    · rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega), h]
    · rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)]

theorem mem_bit {k m : Nat} (h : k < m) (x : Lim) :
    Mem mul (code k) x ↔ (x.val m).testBit k = true := by rw [mem_iff, val_bit x h]

theorem cm_bit {k m : Nat} (h : k < m) (x : Lim) :
    (x.cm m).testBit k = true ↔ ¬ Mem mul (code k) x := by
  have e : x.cm m = 2 ^ m - (x.val m + 1) := by unfold cm; omega
  rw [mem_bit h, e, Nat.testBit_two_pow_sub_succ (x.lt m)]
  simp [h]

/-- Extensionality for set codes. -/
theorem ext_mem {x y : Lim} (h : ∀ k, Mem mul (code k) x ↔ Mem mul (code k) y) : x = y := by
  apply Lim.ext; funext m
  apply Nat.eq_of_testBit_eq
  intro i
  rcases Nat.lt_or_ge i m with h1 | h1
  · have := h i
    rw [mem_bit h1, mem_bit h1] at this
    exact Bool.eq_iff_iff.2 this
  · have hp : 2 ^ m ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) h1
    have a := x.lt m; have b := y.lt m
    rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]

/-- **Full powerset semantics**: every set of naturals has a code. -/
theorem comprehension (S : Nat → Prop) : ∃ x : Lim, ∀ k, Mem mul (code k) x ↔ S k := by
  classical
  let v : Nat → Nat := fun m => Nat.rec 0 (fun n s => (if S n then 2 ^ n else 0) + s) m
  have vs : ∀ m, v (m + 1) = (if S m then 2 ^ m else 0) + v m := fun _ => rfl
  have vl : ∀ m, v m < 2 ^ m := by
    intro m
    induction m with
    | zero => exact Nat.one_pos
    | succ m ih => rw [vs, Nat.pow_succ]; split <;> omega
  refine ⟨⟨v, vl, ?_⟩, ?_⟩
  · intro m; rw [vs]
    split
    · rw [Nat.add_mod_left, Nat.mod_eq_of_lt (vl m)]
    · rw [Nat.zero_add, Nat.mod_eq_of_lt (vl m)]
  · intro k
    have := vl k
    rw [mem_iff, bit_iff]
    show 2 ^ k ≤ v (k + 1) % 2 ^ (k + 1) ↔ _
    rw [Nat.mod_eq_of_lt (vl (k + 1)), vs]
    split
    · rename_i h; simp [h]
    · rename_i h; simp only [h, iff_false]; omega

/-! ### Addition -/

theorem ofNat_val {n k : Nat} (h : n < 2 ^ k) : (ofNat n).val k = n := Nat.mod_eq_of_lt h

theorem exists_cm {w k : Nat} (h : w < 2 ^ k) : ∃ x : Lim, x.cm k = w :=
  ⟨ofNat (2 ^ k - 1 - w), by unfold cm; rw [ofNat_val (by omega)]; omega⟩

theorem maxMask_iff (k : Nat) (a : Lim) : MaxMask mul (code k) a ↔ Full (a.cm k) := by
  have hsub : ∀ c : Lim, (∀ n, IsNum mul n → Lt mul n (code k) → Mem mul n a → Mem mul n c) ↔
      Sub (c.cm k) (a.cm k) := by
    intro c
    constructor
    · intro h i hi
      have hik : i < k := by
        rcases Nat.lt_or_ge i k with h1 | h1
        · exact h1
        · have hp : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) h1
          have b := c.cm_lt k
          rw [Nat.testBit_lt_two_pow (by omega)] at hi; exact absurd hi (by simp)
      rw [cm_bit hik] at hi ⊢
      exact fun h1 => hi (h _ (isNum_code i) ((lt_iff _ _).2 hik) h1)
    · intro h n hn hlt h1
      obtain ⟨i, rfl⟩ := (isNum_iff _).1 hn
      have hik := (lt_iff _ _).1 hlt
      apply Classical.byContradiction
      intro h2
      exact (cm_bit hik a).1 (h i ((cm_bit hik c).2 h2)) h1
  constructor
  · intro h w hw
    have hl := hw.le
    obtain ⟨c, hc⟩ := exists_cm (w := w) (k := k) (by have := a.cm_lt k; omega)
    obtain ⟨u, d, h1, h2⟩ := h c ((hsub c).2 (by rw [hc]; exact hw))
    rw [isComp_iff] at h1; subst h1
    rw [same_iff, comp_cm, hc] at h2
    exact ⟨_, h2⟩
  · intro h c hc
    obtain ⟨u, hu⟩ := h _ ((hsub c).1 hc)
    obtain ⟨x, hx⟩ := exists_cm (w := u % 2 ^ k) (k := k) (Nat.mod_lt _ (Nat.two_pow_pos k))
    refine ⟨x, _, (isComp_iff _ _ _).2 rfl, ?_⟩
    rw [same_iff, comp_cm, hx, ← hu]
    exact dot_congr (a.cm_lt k) (Nat.mod_mod _ _)

theorem period_iff (k i : Nat) (a : Lim) : Period mul (code k) a (code i) ↔ IsOrd (a.cm k) i := by
  have red : ∀ u v : Lim, (∃ p q, IsComp mul p a u ∧ IsComp mul q a v ∧ Same mul (code k) p q) ↔
      dot (a.cm k) (u.cm k) = dot (a.cm k) (v.cm k) := by
    intro u v
    constructor
    · rintro ⟨p, q, h1, h2, h3⟩
      rw [isComp_iff] at h1 h2; subst h1 h2
      rw [same_iff, comp_cm, comp_cm] at h3; exact h3
    · intro h
      exact ⟨_, _, (isComp_iff _ _ _).2 rfl, (isComp_iff _ _ _).2 rfl, by
        rw [same_iff, comp_cm, comp_cm]; exact h⟩
  obtain ⟨o, ho⟩ := isOrd_exists (a.cm k)
  have hok := isOrd_le ho (a.cm_lt k)
  -- at the true exponent the defining equivalence holds
  have main : ∀ u v : Lim, dot (a.cm k) (u.cm k) = dot (a.cm k) (v.cm k) ↔ u.cm o = v.cm o := by
    intro u v
    rw [← u.cm_mod hok, ← v.cm_mod hok]
    constructor
    · intro h
      obtain ⟨t, ht1, ht2⟩ : ∃ t, t + u.cm k % 2 ^ o = 2 ^ o ∧ 1 ≤ t := by
        have := Nat.mod_lt (u.cm k) (Nat.two_pow_pos o)
        exact ⟨2 ^ o - u.cm k % 2 ^ o, by omega, by omega⟩
      -- run the recursion down to a zero
      have step : ∀ t u v, dot (a.cm k) u = dot (a.cm k) v → t ≤ u → t ≤ v →
          dot (a.cm k) (u - t) = dot (a.cm k) (v - t) := by
        intro t u v h h1 h2
        apply dot_down t
        rw [Nat.sub_add_cancel h1, Nat.sub_add_cancel h2]; exact h
      have half : ∀ u v, dot (a.cm k) u = dot (a.cm k) v → u % 2 ^ o ≤ v % 2 ^ o := by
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
  constructor
  · intro h
    have h1 : ∀ u v : Lim, u.cm o = v.cm o ↔ u.cm i = v.cm i := by
      intro u v; rw [← main, ← red, h u v, same_iff]
    have le_of : ∀ p q : Nat, (∀ u v : Lim, u.cm p = v.cm p → u.cm q = v.cm q) → q ≤ p := by
      intro p q h2
      rcases Nat.lt_or_ge p q with h3 | h3
      · exfalso
        have h4 := h2 (code p) (code q) (by rw [code_cm, code_cm]; congr 2; omega)
        rw [code_cm, code_cm] at h4
        have := pow_sub_inj h4; omega
      · exact h3
    have : i = o := Nat.le_antisymm (le_of _ _ fun u v => (h1 u v).1) (le_of _ _ fun u v => (h1 u v).2)
    rw [this]; exact ho
  · intro h u v
    have := ho.unique h
    subst this
    rw [red, main, same_iff]

/-- **Addition is defined by the constant-free formula `Add`.** -/
theorem add_iff (i j k : Nat) : Add mul (code i) (code j) (code k) ↔ i + j = k := by
  have compl : ∀ a b : Lim, (∀ n, IsNum mul n → Lt mul n (code k) →
      (Mem mul n a ↔ ¬ Mem mul n b)) ↔ a.cm k + b.cm k + 1 = 2 ^ k := by
    intro a b
    have hp := Nat.two_pow_pos k
    have ha := a.lt k
    have hbits : a.cm k = b.val k ↔ a.cm k + b.cm k + 1 = 2 ^ k := by
      have := b.lt k; have := a.cm_lt k; unfold cm at *; omega
    rw [← hbits]
    constructor
    · intro h
      apply Nat.eq_of_testBit_eq
      intro i
      rcases Nat.lt_or_ge i k with h1 | h1
      · apply Bool.eq_iff_iff.2
        rw [cm_bit h1, ← mem_bit h1, h _ (isNum_code i) ((lt_iff _ _).2 h1)]
        exact Classical.not_not
      · have hq : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) h1
        have := b.lt k; have := a.cm_lt k
        rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]
    · intro h n hn hlt
      obtain ⟨i, rfl⟩ := (isNum_iff _).1 hn
      have hik := (lt_iff _ _).1 hlt
      rw [mem_bit hik b, ← h, cm_bit hik]
      exact Classical.not_not.symm
  constructor
  · rintro ⟨a, b, h1, h2, h3, h4, h5⟩
    rw [compl] at h1
    exact partition_sound h1 ((maxMask_iff _ _).1 h2) ((maxMask_iff _ _).1 h3)
      ((period_iff _ _ _).1 h4) ((period_iff _ _ _).1 h5)
  · intro h
    obtain ⟨Z, W, h1, h2, h3, h4, h5⟩ := partition_lemma i j
    rw [h] at h1
    obtain ⟨a, ha⟩ := exists_cm (w := Z) (k := k) (by omega)
    obtain ⟨b, hb⟩ := exists_cm (w := W) (k := k) (by omega)
    refine ⟨a, b, (compl a b).2 (by rw [ha, hb]; exact h1), ?_, ?_, ?_, ?_⟩
    · rw [maxMask_iff, ha]; exact h2
    · rw [maxMask_iff, hb]; exact h3
    · rw [period_iff, ha]; exact h4
    · rw [period_iff, hb]; exact h5

/-! ### Rigidity -/

/-- **Rigidity**: a surjective, injective homomorphism of the inverse limit is the identity. -/
theorem rigid (σ τ : Lim → Lim) (hστ : ∀ x, σ (τ x) = x) (hτσ : ∀ x, τ (σ x) = x)
    (hom : ∀ x y, σ (mul x y) = mul (σ x) (σ y)) : ∀ x, σ x = x := by
  have inj : ∀ {x y}, σ x = σ y → x = y := fun {x y} h => by rw [← hτσ x, h, hτσ]
  have hc : ∀ c a b, IsComp mul (σ c) (σ a) (σ b) ↔ IsComp mul c a b := by
    intro c a b
    constructor
    · intro h x; apply inj; rw [hom, hom, hom]; exact h _
    · intro h x; rw [← hστ x, ← hom, ← hom, ← hom, h]
  have hn : ∀ e, IsNum mul (σ e) ↔ IsNum mul e := by
    intro e
    unfold IsNum
    rw [hc]
    have : (∀ y, mul (σ e) y = y) ↔ ∀ y, mul e y = y := by
      constructor
      · intro h y; apply inj; rw [hom]; exact h _
      · intro h y; rw [← hστ y, ← hom, h]
    rw [this]
  -- the order of the number codes is preserved, hence so is every code
  have ex : ∀ k, ∃ j, σ (code k) = code j := fun k => (isNum_iff _).1 ((hn _).2 (isNum_code k))
  have ex' : ∀ j, ∃ k, σ (code k) = code j := by
    intro j
    have h1 : IsNum mul (τ (code j)) := by rw [← hn, hστ]; exact isNum_code j
    obtain ⟨k, hk⟩ := (isNum_iff _).1 h1
    exact ⟨k, by rw [← hk, hστ]⟩
  have mono : ∀ a b i j, σ (code a) = code i → σ (code b) = code j → (i ≤ j ↔ a ≤ b) := by
    intro a b i j h1 h2
    rw [← le_iff, ← le_iff, ← h1, ← h2]; exact hc _ _ _
  have fixed : ∀ k, σ (code k) = code k := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      obtain ⟨j, hj⟩ := ex k
      obtain ⟨l, hl⟩ := ex' k
      have h1 : ¬ j < k := by
        intro h
        have := code_inj (inj ((ih j h).trans hj.symm))
        omega
      have h2 : ¬ l < k := by
        intro h
        have := code_inj ((ih l h).symm.trans hl)
        omega
      have h3 := (mono k l j k hj hl).2 (by omega)
      have : j = k := by omega
      rw [hj, this]
  intro x
  apply ext_mem
  intro k
  constructor
  · intro h f hf
    obtain ⟨c, h1, h2⟩ := h f hf
    rw [next_iff] at hf; subst hf
    refine ⟨τ c, ?_, ?_⟩
    · rw [← hc, hστ, fixed]; exact h1
    · rw [← hc, hστ, fixed]; exact h2
  · intro h f hf
    obtain ⟨c, h1, h2⟩ := h f hf
    rw [next_iff] at hf; subst hf
    refine ⟨σ c, ?_, ?_⟩
    · have := (hc _ _ _).2 h1; rwa [fixed] at this
    · have := (hc _ _ _).2 h2; rwa [fixed] at this

end Lim
end LaverInverseLimit
