import LaverTablesTower.Definable
import LaverTablesTower.Period

/-!
# Composition, codes and formulas inside the finite tables
-/
namespace LaverTablesTower

/-- Composition on residues: `a ∘ b = a * (b + 1) - 1`. -/
def laverComp (m a b : Nat) : Nat := 2 ^ m - 1 - dot (cmask m a) (cmask m b)

theorem laverComp_lt (m a b : Nat) : laverComp m a b < 2 ^ m := by
  have := Nat.two_pow_pos m; unfold laverComp; omega

theorem cmask_comp (m a b : Nat) : cmask m (laverComp m a b) = dot (cmask m a) (cmask m b) := by
  have h1 := dot_le (cmask m a) (cmask m b)
  have h2 := cmask_lt m a
  rw [cmask, Nat.mod_eq_of_lt (laverComp_lt m a b)]
  unfold laverComp; omega

theorem neg_laver (m x y : Nat) : (2 ^ m - laverMul m x y % 2 ^ m) % 2 ^ m =
    dot (cmask m x) (2 ^ m - y % 2 ^ m) % 2 ^ m := by
  have hl := dot_le (cmask m x) (2 ^ m - y % 2 ^ m)
  have hz := cmask_lt m x
  rw [laverMul_eq]
  change (2 ^ m - (2 ^ m - dot (cmask m x) (2 ^ m - y % 2 ^ m)) % 2 ^ m % 2 ^ m) % 2 ^ m = _
  generalize dot (cmask m x) (2 ^ m - y % 2 ^ m) = d at *
  rw [Nat.mod_mod]
  by_cases h : d = 0
  · rw [h, Nat.sub_zero, Nat.mod_self, Nat.sub_zero, Nat.mod_self, Nat.zero_mod]
  · rw [Nat.mod_eq_of_lt (a := 2 ^ m - d) (by omega)]
    congr 1; omega

/-- Composition represents the composition of left translations. -/
theorem laverComp_mul (m a b c : Nat) :
    laverMul m (laverComp m a b) c = laverMul m a (laverMul m b c) := by
  rw [laverMul_eq m (laverComp m a b), laverMul_eq m a]
  change (2 ^ m - dot (cmask m (laverComp m a b)) _) % 2 ^ m = (2 ^ m - dot (cmask m a) _) % 2 ^ m
  rw [cmask_comp, dot_congr (m := m) (cmask_lt m a) (neg_laver m _ _), dot_assoc]

theorem cmask_inj {m a b : Nat} (ha : a < 2 ^ m) (hb : b < 2 ^ m) (h : cmask m a = cmask m b) :
    a = b := by
  unfold cmask at h; rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h; omega

namespace A
variable {m : Nat}

/-- Composition in `A_m`. -/
def comp (a b : A m) : A m := ⟨laverComp m a.val b.val, laverComp_lt _ _ _⟩

/-- `L_a ∘ L_b = L_{a ∘ b}`. -/
theorem comp_mul (a b c : A m) : mul (comp a b) c = mul a (mul b c) :=
  Fin.ext (laverComp_mul _ _ _ _)

/-- `(a ∘ b) + 1 = a * (b + 1)`. -/
theorem succ_comp (a b : A m) : succ (comp a b) = mul a (succ b) := by
  rw [← mul_gen, comp_mul, mul_gen]

theorem succ_inj {a b : A m} (h : succ a = succ b) : a = b := by
  have h1 : (a.val + 1) % 2 ^ m = (b.val + 1) % 2 ^ m := congrArg Fin.val h
  have key : ∀ N x y : Nat, x < N → y < N → (x + 1) % N = (y + 1) % N → x = y := by
    clear h h1 a b
    intro N x y hx hy h
    rcases Nat.lt_or_ge (x + 1) N with h2 | h2 <;> rcases Nat.lt_or_ge (y + 1) N with h3 | h3
    · rw [Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h3] at h; omega
    · have : y + 1 = N := by omega
      rw [this, Nat.mod_self, Nat.mod_eq_of_lt h2] at h; omega
    · have : x + 1 = N := by omega
      rw [this, Nat.mod_self, Nat.mod_eq_of_lt h3] at h; omega
    · omega
  exact Fin.ext (key _ _ _ a.isLt b.isLt h1)

/-- Left translations determine the element. -/
theorem faithful {c d : A m} (h : ∀ x, mul c x = mul d x) : c = d := by
  apply succ_inj; rw [← mul_gen, ← mul_gen, h]

theorem isComp_iff {c a b : A m} : IsComp mul c a b ↔ c = comp a b := by
  constructor
  · intro h; apply faithful; intro x; rw [h x, comp_mul]
  · intro h x; rw [h, comp_mul]

theorem comp_assoc (a b c : A m) : comp (comp a b) c = comp a (comp b c) := by
  apply faithful; intro x; rw [comp_mul, comp_mul, comp_mul, comp_mul]

theorem zero_comp (a : A m) : comp (cls m 0) a = a := by
  apply faithful; intro x; rw [comp_mul, zero_mul]

theorem comp_zero (a : A m) : comp a (cls m 0) = a := by
  apply faithful; intro x; rw [comp_mul, zero_mul]

/-- The exchange law `a ∘ b = (a * b) ∘ a`. -/
theorem comp_exchange (a b : A m) : comp a b = comp (mul a b) a := by
  apply faithful; intro x; rw [comp_mul, comp_mul, mul_distrib]

/-- Left translations respect composition: `a * (b ∘ c) = (a * b) ∘ (a * c)`. -/
theorem mul_comp (a b c : A m) : mul a (comp b c) = comp (mul a b) (mul a c) := by
  have key : ∀ x (b : A m), 2 ^ m - b.val = x → ∀ c,
      mul a (comp b c) = comp (mul a b) (mul a c) := by
    intro x
    induction x using Nat.strongRecOn with
    | ind x ih =>
      intro b hb c
      have zero : ∀ c, mul a (comp (cls m 0) c) = comp (mul a (cls m 0)) (mul a c) := by
        intro c; rw [zero_comp, mul_zero, zero_comp]
      -- the law for `succ (b ∘ c)`, which is `0` or larger than `b`
      have next : ∀ u d : A m, u = cls m 0 ∨ b.val < u.val →
          mul a (comp u d) = comp (mul a u) (mul a d) := by
        intro u d hu
        rcases hu with rfl | hu
        · exact zero d
        · exact ih _ (by have := u.isLt; omega) u rfl d
      by_cases h0 : b.val = 0
      · have e : b = cls m 0 := by rw [← cls_val b, h0]
        rw [e]; exact zero c
      have step : ∀ c, mul a (comp b c) = comp (mul a b) (mul a c) →
          mul a (comp b (succ c)) = comp (mul a b) (mul a (succ c)) := by
        intro c hc
        have hu : succ (comp b c) = cls m 0 ∨ b.val < (succ (comp b c)).val := by
          rw [succ_comp]
          rcases laverMul_gt b.isLt (succ c).val with h1 | h1
          · left; apply Fin.ext; show laverMul m _ _ = 0 % 2 ^ m; rw [h1, Nat.zero_mod]
          · right; exact h1
        have e1 : comp b (succ c) = comp (succ (comp b c)) b := by
          rw [comp_exchange, succ_comp]
        have e2 : mul a (succ (comp b c)) = mul (mul a b) (mul a (succ c)) := by
          rw [← mul_gen (comp b c), mul_distrib, hc, comp_mul, ← mul_distrib, mul_gen]
        rw [e1, next _ _ hu, e2, ← comp_exchange]
      obtain ⟨n, rfl⟩ := exists_succ c
      rw [← succ_cls]
      apply step
      induction n with
      | zero => rw [comp_zero, mul_zero, comp_zero]
      | succ n ihn => rw [← succ_cls]; exact step _ ihn
  exact key _ b rfl c

/-! ### Codes -/

/-- The element `-2 ^ k` of `A_m`; it is `0` when `m ≤ k`. -/
def code (m k : Nat) : A m := ⟨2 ^ m - 2 ^ min k m, by
  have := Nat.two_pow_pos m; have := Nat.two_pow_pos (min k m); omega⟩

theorem code_top (m : Nat) : code m m = cls m 0 := by
  apply Fin.ext; show 2 ^ m - 2 ^ min m m = 0 % 2 ^ m
  rw [Nat.min_self, Nat.sub_self, Nat.zero_mod]

theorem cmask_code (m k : Nat) : cmask m (code m k).val = 2 ^ min k m - 1 := by
  have h1 : 2 ^ min k m ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (Nat.min_le_right _ _)
  have h2 := Nat.two_pow_pos (min k m)
  show 2 ^ m - 1 - (2 ^ m - 2 ^ min k m) % 2 ^ m = _
  rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem ext_cmask {a b : A m} (h : cmask m a.val = cmask m b.val) : a = b :=
  Fin.ext (cmask_inj a.isLt b.isLt h)

/-- **Idempotents of the composition** are exactly `2 ^ m - 2 ^ k` for `k ≤ m`. -/
theorem idem_iff (e : A m) : comp e e = e ↔ ∃ k, k ≤ m ∧ e = code m k := by
  constructor
  · intro h
    have h1 : dot (cmask m e.val) (cmask m e.val) = cmask m e.val := by
      rw [← cmask_comp]; exact congrArg (fun t : A m => cmask m t.val) h
    obtain ⟨k, hk, h2⟩ := idem_mask m (cmask_lt m e.val) h1
    exact ⟨k, hk, ext_cmask (by rw [h2, cmask_code, Nat.min_eq_left hk])⟩
  · rintro ⟨k, hk, rfl⟩
    apply ext_cmask
    show cmask m (laverComp m _ _) = _
    rw [cmask_comp, cmask_code, Nat.min_eq_left hk, full_dot]
    exact Nat.mod_eq_of_lt (by have := Nat.two_pow_pos k; omega)

/-- The finite tables are a `Reading`; the available widths are `0, …, m`. -/
def reading (m : Nat) : Reading (A m) mul where
  W k := k ≤ m
  cm x k := cmask m x.val % 2 ^ k
  code := code m
  comp := comp
  down h h' := Nat.le_trans h h'
  isComp := isComp_iff
  ext h := ext_cmask (by
    have := h m (Nat.le_refl m)
    rwa [Nat.mod_eq_of_lt (cmask_lt _ _), Nat.mod_eq_of_lt (cmask_lt _ _)] at this)
  lt _ _ _ := Nat.mod_lt _ (Nat.two_pow_pos _)
  mod _ _ _ h _ := Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 h)
  comp_cm a b {k} h := by
    show cmask m (laverComp m a.val b.val) % 2 ^ k = _
    rw [cmask_comp, dot_mod]
    exact dot_congr (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.mod_mod _ _).symm
  code_cm {j k} hj hk := by
    show cmask m (code m j).val % 2 ^ k = _
    rw [cmask_code, Nat.min_eq_left hj]
    have h1 := Nat.two_pow_pos j; have h2 := Nat.two_pow_pos k
    rcases Nat.le_total j k with h | h
    · have := Nat.pow_le_pow_right (n := 2) (by omega) h
      rw [Nat.min_eq_left h, Nat.mod_eq_of_lt (by omega)]
    · obtain ⟨t, rfl⟩ : ∃ t, j = k + t := ⟨j - k, by omega⟩
      rw [Nat.min_eq_right h, big_index, mul_add_mod_low (by omega)]
  surj {w k} hk hw := by
    have h1 : 2 ^ k ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hk
    refine ⟨⟨2 ^ m - 1 - w, by omega⟩, ?_⟩
    show cmask m (2 ^ m - 1 - w) % 2 ^ k = w
    have : cmask m (2 ^ m - 1 - w) = w := by
      unfold cmask; rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [this, Nat.mod_eq_of_lt hw]
  idem h := by
    rw [isComp_iff] at h
    left; exact (idem_iff _).1 h.symm

/-- The order `2 ^ 0, …, 2 ^ m` is defined by `Le` on the codes. -/
theorem le_iff {j k : Nat} (hj : j ≤ m) (hk : k ≤ m) : Le mul (code m j) (code m k) ↔ j ≤ k :=
  (reading m).le_iff hj hk

/-- The successor of a position. -/
theorem next_iff {k : Nat} (hk : k < m) (f : A m) :
    Next mul (code m k) f ↔ f = code m (k + 1) := (reading m).next_iff hk f

/-- Nonidentity idempotents are the codes of the positions `0, …, m - 1`. -/
theorem isNum_iff (e : A m) : IsNum mul e ↔ ∃ k, k < m ∧ e = code m k := by
  constructor
  · intro h
    obtain ⟨k, hk, rfl⟩ := (reading m).isNum_exists h
    refine ⟨k, ?_, rfl⟩
    rcases Nat.lt_or_eq_of_le (show k ≤ m from hk) with h1 | h1
    · exact h1
    · subst h1; exact absurd (fun x => by
        show mul (code k k) x = x; rw [code_top, zero_mul]) h.2
  · rintro ⟨k, hk, rfl⟩
    exact (reading m).isNum_code (k := m) hk (Nat.le_refl m)

theorem cmask_bit {x k : Nat} (hx : x < 2 ^ m) (hk : k < m) :
    (cmask m x).testBit k = !x.testBit k := by
  have e : cmask m x = 2 ^ m - (x + 1) := by unfold cmask; rw [Nat.mod_eq_of_lt hx]; omega
  rw [e, Nat.testBit_two_pow_sub_succ hx]; simp [hk]

/-- **Binary digits inside `A_m`**: `Digit` reads digit `k` of the residue, for every `k < m`. -/
theorem digit_iff {k : Nat} (hk : k < m) (x : A m) :
    Digit mul (code m k) x ↔ x.val.testBit k = true := by
  have h := (reading m).digit_iff hk (Nat.le_refl m) x
  have e : (reading m).cm x m = cmask m x.val := Nat.mod_eq_of_lt (cmask_lt _ _)
  rw [e, cmask_bit x.isLt hk] at h
  exact h.trans (by simp)

/-- **Divisibility inside `A_m`** by `2 ^ k`, for every `k ≤ m`. -/
theorem divides_iff {k : Nat} (hk : k ≤ m) (x : A m) :
    Divides mul (code m k) x ↔ 2 ^ k ∣ x.val := by
  have h := (reading m).divides_iff hk x
  have h1 := x.isLt
  have hp := Nat.two_pow_pos k
  obtain ⟨t, ht⟩ : 2 ^ k ∣ 2 ^ m := Nat.pow_dvd_pow 2 hk
  refine h.trans ?_
  show cmask m x.val % 2 ^ k = 2 ^ k - 1 ↔ _
  have e : cmask m x.val + x.val + 1 = 2 ^ k * t := by
    unfold cmask; rw [Nat.mod_eq_of_lt h1]; omega
  have hd := Nat.div_add_mod (cmask m x.val) (2 ^ k)
  have hl := Nat.mod_lt (cmask m x.val) hp
  constructor
  · intro h2
    rw [h2] at hd
    have h3 : 2 ^ k * (cmask m x.val / 2 ^ k + 1) + x.val = 2 ^ k * t := by
      rw [Nat.mul_add]; omega
    exact (Nat.dvd_add_right (Nat.dvd_mul_right _ _)).1 (h3 ▸ Nat.dvd_mul_right _ _)
  · intro h2
    have h3 : 2 ^ k ∣ cmask m x.val % 2 ^ k + 1 := by
      have h4 : 2 ^ k * (cmask m x.val / 2 ^ k) + x.val + (cmask m x.val % 2 ^ k + 1) =
          2 ^ k * t := by omega
      exact (Nat.dvd_add_right (Nat.dvd_add (Nat.dvd_mul_right _ _) h2)).1
        (h4 ▸ Nat.dvd_mul_right _ _)
    have := Nat.le_of_dvd (by omega) h3
    omega

/-- **Addition of positions inside `A_m`**, for `i, j, k ≤ m`. -/
theorem add_iff {i j k : Nat} (hi : i ≤ m) (hj : j ≤ m) (hk : k ≤ m) :
    Add mul (code m i) (code m j) (code m k) ↔ i + j = k := (reading m).add_iff hi hj hk

/-- The finite boundary: a sum larger than `m` has no code in `A_m`. -/
theorem add_overflow {i j : Nat} (hi : i ≤ m) (hj : j ≤ m) (h : m < i + j) :
    ¬ ∃ e : A m, IsComp mul e e e ∧ Add mul (code m i) (code m j) e := by
  rintro ⟨e, h1, h2⟩
  obtain ⟨k, hk, rfl⟩ := (idem_iff e).1 (isComp_iff.1 h1).symm
  have := (add_iff hi hj hk).1 h2
  omega

/-- The finite boundary for digits: with `NextNum` in place of `Next` the top position has no
successor, and the digit formula becomes vacuously true for every element. -/
theorem digitNum_top (x : A (m + 1)) : DigitNum mul (code (m + 1) m) x := by
  rintro f ⟨h1, h2, _⟩
  obtain ⟨k, hk, rfl⟩ := (isNum_iff f).1 h1
  have := ((reading (m + 1)).lt_iff (show m ≤ m + 1 by omega) (show k ≤ m + 1 by omega)).1 h2
  omega

/-- The element `2 ^ k` is the one whose only digit is at position `k`. -/
theorem pow_iff {k : Nat} (hk : k < m) (x : A m) :
    (∀ n, IsNum mul n → (Digit mul n x ↔ n = code m k)) ↔ x.val = 2 ^ k := by
  have inj : ∀ {i}, i < m → (code m i = code m k ↔ i = k) := fun {i} hi =>
    ⟨fun h => (reading m).code_inj (show i ≤ m by omega) (show k ≤ m by omega) h,
      fun h => by rw [h]⟩
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rcases Nat.lt_or_ge i m with h1 | h1
    · have h2 := h _ ((isNum_iff _).2 ⟨i, h1, rfl⟩)
      rw [digit_iff h1, inj h1] at h2
      rw [Nat.testBit_two_pow, Bool.eq_iff_iff, h2]
      simp [eq_comm]
    · have h3 : 2 ^ m ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) h1
      have h4 := x.isLt
      rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_two_pow]
      simp; omega
  · intro h n hn
    obtain ⟨i, hi, rfl⟩ := (isNum_iff n).1 hn
    rw [digit_iff hi, inj hi, h, Nat.testBit_two_pow]
    simp [eq_comm]

/-- **Rigidity of `A_m`**: every automorphism is the identity. -/
theorem rigid (s t : A m → A m) (hst : ∀ x, s (t x) = x) (hts : ∀ x, t (s x) = x)
    (hom : ∀ x y, s (mul x y) = mul (s x) (s y)) : ∀ x, s x = x :=
  (reading m).rigid s t hst hts hom

end A
end LaverTablesTower
