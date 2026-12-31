import LaverInverseLimit.Partition

/-!
# The inverse limit and its element-level structure
-/
namespace LaverInverseLimit

/-- The inverse limit of the finite Laver tables. -/
@[ext] structure Lim where
  val : Nat → Nat
  lt : ∀ m, val m < 2 ^ m
  coh : ∀ m, val (m + 1) % 2 ^ m = val m

namespace Lim

def cm (x : Lim) (m : Nat) : Nat := 2 ^ m - 1 - x.val m

theorem cm_lt (x : Lim) (m : Nat) : x.cm m < 2 ^ m := by
  have := Nat.two_pow_pos m; unfold cm; omega

theorem val_eq (x : Lim) (m : Nat) : x.val m = 2 ^ m - 1 - x.cm m := by
  have := x.lt m; unfold cm; omega

theorem compl_mod {m d : Nat} (h : d < 2 ^ (m + 1)) :
    (2 ^ (m + 1) - 1 - d) % 2 ^ m = 2 ^ m - 1 - d % 2 ^ m := by
  have hp := Nat.two_pow_pos m
  rw [Nat.pow_succ] at h ⊢
  by_cases h1 : d < 2 ^ m
  · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  · rw [Nat.mod_eq_sub_mod (a := d) (by omega), Nat.mod_eq_of_lt (a := d - 2 ^ m) (by omega),
      Nat.mod_eq_of_lt (by omega)]; omega

theorem cm_coh (x : Lim) (m : Nat) : x.cm (m + 1) % 2 ^ m = x.cm m := by
  unfold cm; rw [compl_mod (x.lt _), x.coh]

theorem val_mod (x : Lim) {k m : Nat} (h : k ≤ m) : x.val m % 2 ^ k = x.val k := by
  obtain ⟨d, rfl⟩ : ∃ d, m = k + d := ⟨m - k, by omega⟩
  induction d with
  | zero => exact Nat.mod_eq_of_lt (x.lt k)
  | succ d ih =>
    rw [← Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (show k ≤ k + d by omega)), ← Nat.add_assoc,
      x.coh, ih (by omega)]

theorem cm_mod (x : Lim) {k m : Nat} (h : k ≤ m) : x.cm m % 2 ^ k = x.cm k := by
  obtain ⟨d, rfl⟩ : ∃ d, m = k + d := ⟨m - k, by omega⟩
  induction d with
  | zero => exact Nat.mod_eq_of_lt (x.cm_lt k)
  | succ d ih =>
    rw [← Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (show k ≤ k + d by omega)), ← Nat.add_assoc,
      x.cm_coh, ih (by omega)]

theorem ext_cm {x y : Lim} (h : ∀ m, x.cm m = y.cm m) : x = y := by
  apply Lim.ext; funext m; rw [val_eq, val_eq, h]

/-- Coordinatewise Laver multiplication. -/
def mul (x y : Lim) : Lim where
  val m := laverMul m (x.val m) (y.val m)
  lt m := laverMul_lt _ _ _
  coh m := by rw [laverMul_reduce, x.coh, y.coh]

def comp (x y : Lim) : Lim where
  val m := 2 ^ m - 1 - dot (x.cm m) (y.cm m)
  lt m := by have := Nat.two_pow_pos m; omega
  coh m := by
    have h1 := dot_le (x.cm (m + 1)) (y.cm (m + 1))
    have h2 := x.cm_lt (m + 1)
    rw [compl_mod (by omega), dot_mod, x.cm_coh]
    congr 1
    apply dot_congr (x.cm_lt m)
    rw [y.cm_coh, Nat.mod_eq_of_lt (y.cm_lt m)]

theorem comp_cm (x y : Lim) (m : Nat) : (comp x y).cm m = dot (x.cm m) (y.cm m) := by
  have h1 := dot_le (x.cm m) (y.cm m)
  have h2 := x.cm_lt m
  show 2 ^ m - 1 - (2 ^ m - 1 - dot (x.cm m) (y.cm m)) = _
  omega

theorem mul_leftDistrib (x y z : Lim) : mul x (mul y z) = mul (mul x y) (mul x z) := by
  apply Lim.ext; funext m; exact laverMul_leftDistrib _ _ _ _

theorem neg_laver (m x y : Nat) : (2 ^ m - laverMul m x y % 2 ^ m) % 2 ^ m =
    dot (2 ^ m - 1 - x % 2 ^ m) (2 ^ m - y % 2 ^ m) % 2 ^ m := by
  have hp := Nat.two_pow_pos m
  have hx := Nat.mod_lt x hp
  have hl := dot_le (2 ^ m - 1 - x % 2 ^ m) (2 ^ m - y % 2 ^ m)
  rw [laverMul_eq]
  generalize dot (2 ^ m - 1 - x % 2 ^ m) (2 ^ m - y % 2 ^ m) = d at *
  rw [Nat.mod_mod]
  by_cases h : d = 0
  · rw [h, Nat.sub_zero, Nat.mod_self, Nat.sub_zero, Nat.mod_self, Nat.zero_mod]
  · rw [Nat.mod_eq_of_lt (a := 2 ^ m - d) (by omega)]
    congr 1; omega

theorem comp_mul (x y z : Lim) : mul (comp x y) z = mul x (mul y z) := by
  apply Lim.ext; funext m
  show laverMul m ((comp x y).val m) (z.val m) = laverMul m (x.val m) (laverMul m (y.val m) (z.val m))
  rw [laverMul_eq m ((comp x y).val m), laverMul_eq m (x.val m)]
  congr 2
  have e1 : 2 ^ m - 1 - x.val m % 2 ^ m = x.cm m := by rw [Nat.mod_eq_of_lt (x.lt m)]; rfl
  have e2 : 2 ^ m - 1 - y.val m % 2 ^ m = y.cm m := by rw [Nat.mod_eq_of_lt (y.lt m)]; rfl
  have e3 : 2 ^ m - 1 - (comp x y).val m % 2 ^ m = (comp x y).cm m := by
    rw [Nat.mod_eq_of_lt ((comp x y).lt m)]; rfl
  rw [e1, e3, comp_cm, dot_congr (m := m) (x.cm_lt m) (neg_laver m _ _), e2, dot_assoc]

/-- The element with all coordinates `n mod 2 ^ m`. -/
def ofNat (n : Nat) : Lim where
  val m := n % 2 ^ m
  lt m := Nat.mod_lt _ (Nat.two_pow_pos m)
  coh m := Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))

theorem faithful {c d : Lim} (h : ∀ x, mul c x = mul d x) : c = d := by
  apply Lim.ext; funext m
  have h1 := congrArg (fun t => t.val (m + 1)) (h (ofNat 1))
  have h2 : laverMul (m + 1) (c.val (m + 1)) (1 % 2 ^ (m + 1)) =
    laverMul (m + 1) (d.val (m + 1)) (1 % 2 ^ (m + 1)) := h1
  rw [Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega)), laverMul_one, laverMul_one] at h2
  rw [← c.coh, ← d.coh]
  have hc := c.lt (m + 1); have hd := d.lt (m + 1)
  congr 1
  generalize 2 ^ (m + 1) = N at *
  rcases Nat.lt_or_ge (c.val (m + 1) + 1) N with a | a <;>
    rcases Nat.lt_or_ge (d.val (m + 1) + 1) N with b | b
  · rw [Nat.mod_eq_of_lt a, Nat.mod_eq_of_lt b] at h2; omega
  · have : d.val (m + 1) + 1 = N := by omega
    rw [this, Nat.mod_self, Nat.mod_eq_of_lt a] at h2; omega
  · have : c.val (m + 1) + 1 = N := by omega
    rw [this, Nat.mod_self, Nat.mod_eq_of_lt b] at h2; omega
  · omega

/-- The number code of `k`: the 2-adic integer `-2 ^ k`. -/
def code (k : Nat) : Lim where
  val m := 2 ^ m - 2 ^ min k m
  lt m := by have := Nat.two_pow_pos m; have := Nat.two_pow_pos (min k m); omega
  coh m := by
    have hp := Nat.two_pow_pos m
    rcases Nat.lt_or_ge k (m + 1) with h | h
    · rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)]
      have h1 : 2 ^ k ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (by omega)
      have h2 := Nat.two_pow_pos k
      rw [Nat.pow_succ, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    · rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)]
      simp

theorem code_cm (k m : Nat) : (code k).cm m = 2 ^ min k m - 1 := by
  have h1 : 2 ^ min k m ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (Nat.min_le_right _ _)
  have h2 := Nat.two_pow_pos (min k m)
  show 2 ^ m - 1 - (2 ^ m - 2 ^ min k m) = _
  omega

theorem code_comp_cm (k : Nat) (x : Lim) (m : Nat) :
    (comp (code k) x).cm m = x.cm (min k m) := by
  rw [comp_cm, code_cm, full_dot, x.cm_mod (Nat.min_le_right _ _)]

theorem pow_sub_inj {a b : Nat} (h : 2 ^ a - 1 = 2 ^ b - 1) : a = b := by
  have h1 := Nat.two_pow_pos a; have h2 := Nat.two_pow_pos b
  exact (Nat.pow_right_inj (by omega)).1 (show 2 ^ a = 2 ^ b by omega)

theorem code_inj {j k : Nat} (h : code j = code k) : j = k := by
  have h1 := congrArg (fun t => t.cm (j + k)) h
  simp only [code_cm] at h1
  have := pow_sub_inj h1; omega

/-- Idempotent masks are exactly the initial segments. -/
theorem idem_mask : ∀ m {z}, z < 2 ^ m → dot z z = z → ∃ k, k ≤ m ∧ z = 2 ^ k - 1 := by
  intro m
  induction m with
  | zero => intro z hz _; exact ⟨0, Nat.le_refl _, by simp at hz; simp [hz]⟩
  | succ m ih =>
    intro z hz hi
    by_cases hc : z < 2 ^ m
    · obtain ⟨k, hk, h⟩ := ih hc hi; exact ⟨k, by omega, h⟩
    · have hp := Nat.two_pow_pos m
      have hz' := hz
      rw [Nat.pow_succ] at hz
      obtain ⟨y, rfl⟩ : ∃ y, z = 2 ^ m + y := ⟨z - 2 ^ m, by omega⟩
      have hy : y < 2 ^ m := by omega
      have h1 := dot_mod_top hy (2 ^ m + y)
      rw [hi, Nat.add_mod_left, Nat.mod_eq_of_lt hy,
        dot_congr (w' := y) hy (by rw [Nat.add_mod_left])] at h1
      obtain ⟨k, hk, h⟩ := ih hy h1.symm
      by_cases hkm : k = m
      · refine ⟨m + 1, Nat.le_refl _, ?_⟩; rw [h, hkm, Nat.pow_succ]; omega
      · exfalso
        have hkp := Nat.two_pow_pos k
        obtain ⟨o, ho⟩ := isOrd_exists (2 ^ m + y)
        have h2 := index_of_top ho hi
        have h3 := (ho.zero_iff _).2 h2
        -- the shift formula evaluates this entry
        have hH : Hyp (2 ^ (m - k)) k := by
          apply (absorb k).hyp (e := 0) _ (Nat.one_dvd _)
          exact .top (y := 0) (.zero 0) (Nat.two_pow_pos _)
        have h4 := shift_formula hH (2 ^ (m - k) + 1) 0 hkp
        have h5 : 2 ^ k * 2 ^ (m - k) = 2 ^ m := by rw [← Nat.pow_add]; congr 1; omega
        rw [Nat.mul_add, h5, Nat.mul_one, Nat.add_zero, Nat.add_zero, ← h] at h4
        have h6 : 2 ^ m + y + 1 = 2 ^ m + 2 ^ k := by omega
        rw [h6, h4] at h3
        obtain ⟨o', ho'⟩ := isOrd_exists (2 ^ m)
        have h7 := (ho'.zero_iff _).1 h3
        have h8 : o' = 0 := by
          rcases o' with _ | o'
          · rfl
          · exfalso
            have h9 : 2 ∣ 2 ^ (m - k) := by
              obtain ⟨d, hd⟩ : ∃ d, m - k = d + 1 := ⟨m - k - 1, by omega⟩
              rw [hd, Nat.pow_succ]; exact Nat.dvd_mul_left _ _
            have h10 := Nat.dvd_trans (show 2 ∣ 2 ^ (o' + 1) from ⟨2 ^ o', by
              rw [Nat.pow_succ, Nat.mul_comm]⟩) h7
            have := (Nat.dvd_add_right h9).1 h10
            omega
        subst h8
        have h11 := (ho'.zero_iff (2 ^ (m + 1) - 1)).2 (Nat.one_dvd _)
        rw [dot_neg_one (by rw [Nat.pow_succ]; omega)] at h11
        omega

end Lim
end LaverInverseLimit
