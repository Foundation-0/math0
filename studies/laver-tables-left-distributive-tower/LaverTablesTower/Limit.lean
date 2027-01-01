import LaverTablesTower.Critical

/-!
# The inverse limit and its element-level structure
-/
namespace LaverTablesTower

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

/-- `comp` represents the composition of left translations. -/
theorem comp_mul (x y z : Lim) : mul (comp x y) z = mul x (mul y z) := by
  apply Lim.ext; funext m
  have e : (comp x y).val m = laverComp m (x.val m) (y.val m) := by
    show 2 ^ m - 1 - dot (x.cm m) (y.cm m) = _
    unfold laverComp cmask cm
    rw [Nat.mod_eq_of_lt (x.lt m), Nat.mod_eq_of_lt (y.lt m)]
  show laverMul m ((comp x y).val m) _ = _
  rw [e, laverComp_mul]; rfl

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

theorem mul_zero_left (y : Lim) : mul (ofNat 0) y = y := by
  apply Lim.ext; funext m
  show laverMul m (0 % 2 ^ m) (y.val m) = y.val m
  rw [Nat.zero_mod, laverMul_zero_left, Nat.mod_eq_of_lt (y.lt m)]

theorem mul_zero_right (x : Lim) : mul x (ofNat 0) = ofNat 0 := by
  apply Lim.ext; funext m
  show laverMul m (x.val m) (0 % 2 ^ m) = 0 % 2 ^ m
  rw [Nat.zero_mod, laverMul_zero_right]

theorem isId_iff (e : Lim) : IsId mul e ↔ e = ofNat 0 :=
  ⟨fun h => faithful fun x => by rw [h x, mul_zero_left], fun h x => by rw [h, mul_zero_left]⟩

theorem isComp_iff {c a b : Lim} : IsComp mul c a b ↔ c = comp a b :=
  ⟨fun h => faithful fun x => by rw [h x, comp_mul], fun h x => by rw [h, comp_mul]⟩

/-- **Idempotents of the composition in the limit** are the codes and the identity. -/
theorem idem_cases {e : Lim} (h : IsComp mul e e e) : (∃ k, e = code k) ∨ IsId mul e := by
  rw [isComp_iff] at h
  have hz : ∀ m, dot (e.cm m) (e.cm m) = e.cm m := by
    intro m; rw [← comp_cm, ← h]
  by_cases hall : ∀ m, e.cm m = 2 ^ m - 1
  · right; rw [isId_iff]; apply ext_cm; intro m
    rw [hall]; show _ = 2 ^ m - 1 - 0 % 2 ^ m; rw [Nat.zero_mod, Nat.sub_zero]
  · left
    have ⟨m0, hm0⟩ : ∃ m, e.cm m ≠ 2 ^ m - 1 := Classical.not_forall.1 hall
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
          rw [big_index, mul_add_mod_low (by have := Nat.two_pow_pos (m0 + d); omega)] at h3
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
      rw [Nat.min_eq_right h1, big_index, mul_add_mod_low (by have := Nat.two_pow_pos m; omega)]

/-- The limit is a `Reading` in which every width is available. -/
def reading : Reading Lim mul where
  W _ := True
  cm := cm
  code := code
  comp := comp
  down _ _ := trivial
  isComp := isComp_iff
  ext h := ext_cm fun m => h m trivial
  lt x _ _ := x.cm_lt _
  mod x _ _ h _ := x.cm_mod h
  comp_cm a b _ _ := comp_cm a b _
  code_cm _ _ := code_cm _ _
  surj {w k} _ hw := by
    refine ⟨ofNat (2 ^ k - 1 - w), ?_⟩
    show 2 ^ k - 1 - (2 ^ k - 1 - w) % 2 ^ k = w
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  idem h := (idem_cases h).imp (fun ⟨k, hk⟩ => ⟨k, trivial, hk⟩) id

theorem code_inj {j k : Nat} (h : code j = code k) : j = k := reading.code_inj trivial trivial h

/-- Nonidentity idempotents are exactly the codes `-2 ^ k`, `k ∈ ℕ`. -/
theorem isNum_iff (e : Lim) : IsNum mul e ↔ ∃ k, e = code k :=
  ⟨fun h => (reading.isNum_exists h).imp fun _ h => h.2,
    fun ⟨k, hk⟩ => hk ▸ reading.isNum_code (Nat.lt_succ_self k) trivial⟩

theorem le_iff (j k : Nat) : Le mul (code j) (code k) ↔ j ≤ k := reading.le_iff trivial trivial

theorem next_iff (k : Nat) (f : Lim) : Next mul (code k) f ↔ f = code (k + 1) :=
  reading.next_iff trivial f

/-- **Binary digits in the limit**, by the same formula as in `A_m`. -/
theorem digit_iff {k m : Nat} (h : k < m) (x : Lim) :
    Digit mul (code k) x ↔ (x.val m).testBit k = true := by
  refine (reading.digit_iff h trivial x).trans ?_
  show (x.cm m).testBit k = false ↔ _
  have e : x.cm m = 2 ^ m - (x.val m + 1) := by unfold cm; omega
  rw [e, Nat.testBit_two_pow_sub_succ (x.lt m)]
  simp [h]

/-- **Divisibility in the limit**: `x` vanishes modulo `2 ^ k`. -/
theorem divides_iff (k : Nat) (x : Lim) : Divides mul (code k) x ↔ x.val k = 0 := by
  refine (reading.divides_iff trivial x).trans ?_
  show 2 ^ k - 1 - x.val k = 2 ^ k - 1 ↔ _
  have := x.lt k; omega

/-- **Addition of positions in the limit**, total on all of `ℕ`. -/
theorem add_iff (i j k : Nat) : Add mul (code i) (code j) (code k) ↔ i + j = k :=
  reading.add_iff trivial trivial trivial

/-- Addition of positions is total in the limit; compare `A.add_overflow`. -/
theorem add_total (i j : Nat) : ∃ k, Add mul (code i) (code j) (code k) :=
  ⟨i + j, (add_iff _ _ _).2 rfl⟩

/-- The integer `2 ^ k` is the element whose only digit is at position `k`. -/
theorem pow_iff (k : Nat) (x : Lim) :
    (∀ n, IsNum mul n → (Digit mul n x ↔ n = code k)) ↔ x = ofNat (2 ^ k) := by
  have dig : ∀ i, Digit mul (code i) (ofNat (2 ^ k)) ↔ i = k := by
    intro i
    rw [digit_iff (Nat.lt_succ_self i)]
    show (2 ^ k % 2 ^ (i + 1)).testBit i = true ↔ _
    rw [Nat.testBit_mod_two_pow, Nat.testBit_two_pow]
    simp [eq_comm]
  constructor
  · intro h
    apply reading.ext_digit
    intro i _
    show Digit mul (code i) x ↔ Digit mul (code i) _
    rw [dig, h _ ((isNum_iff _).2 ⟨i, rfl⟩)]
    exact ⟨code_inj, fun h => by rw [h]⟩
  · rintro rfl n hn
    obtain ⟨i, rfl⟩ := (isNum_iff _).1 hn
    rw [dig]
    exact ⟨fun h => by rw [h], code_inj⟩

/-- **Rigidity of the limit.** -/
theorem rigid (s t : Lim → Lim) (hst : ∀ x, s (t x) = x) (hts : ∀ x, t (s x) = x)
    (hom : ∀ x y, s (mul x y) = mul (s x) (s y)) : ∀ x, s x = x := reading.rigid s t hst hts hom

/-! ### Projections and the 2-adic integers -/

/-- The canonical projection `L → A_m`. -/
def proj (m : Nat) (x : Lim) : A m := ⟨x.val m, x.lt m⟩

/-- **Projections are homomorphisms.** -/
theorem proj_mul (m : Nat) (x y : Lim) : proj m (mul x y) = A.mul (proj m x) (proj m y) := rfl

theorem proj_surjective (m : Nat) (a : A m) : ∃ x, proj m x = a :=
  ⟨ofNat a.val, Fin.ext (Nat.mod_eq_of_lt a.isLt)⟩

/-- Projections are compatible with the reduction maps. -/
theorem proj_reduce (m : Nat) (x : Lim) : A.cls m (proj (m + 1) x).val = proj m x :=
  Fin.ext (x.coh m)

theorem proj_code (m k : Nat) : proj m (code k) = A.code m k := rfl

/-- **Universal property**: coherent maps into the tables factor uniquely through the limit. -/
theorem lift_unique {T : Type} (f : ∀ m, T → A m)
    (h : ∀ m t, A.cls m (f (m + 1) t).val = f m t) :
    ∃ g : T → Lim, (∀ m t, proj m (g t) = f m t) ∧
      ∀ g' : T → Lim, (∀ m t, proj m (g' t) = f m t) → g' = g := by
  refine ⟨fun t => ⟨fun m => (f m t).val, fun m => (f m t).isLt, fun m => congrArg Fin.val (h m t)⟩,
    fun _ _ => rfl, fun g' h' => ?_⟩
  funext t; apply Lim.ext; funext m
  exact congrArg Fin.val (h' m t)

/-- Coordinatewise addition: the additive group of the 2-adic integers. -/
def add (x y : Lim) : Lim where
  val m := (x.val m + y.val m) % 2 ^ m
  lt m := Nat.mod_lt _ (Nat.two_pow_pos m)
  coh m := by
    rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega)), Nat.add_mod, x.coh, y.coh]

/-- `x * 1 = x + 1` in the limit. -/
theorem mul_one (x : Lim) : mul x (ofNat 1) = add x (ofNat 1) := by
  apply Lim.ext; funext m
  show laverMul m (x.val m) (1 % 2 ^ m) = (x.val m + 1 % 2 ^ m) % 2 ^ m
  rw [laverMul_mod_right, laverMul_one, Nat.add_mod_mod]

/-- Residue modulo `2 ^ m` of the 2-adic integer with the given binary digits. -/
def resid (d : Nat → Bool) : Nat → Nat
  | 0 => 0
  | m + 1 => resid d m + (if d m then 2 ^ m else 0)

theorem resid_lt (d : Nat → Bool) : ∀ m, resid d m < 2 ^ m := by
  intro m
  induction m with
  | zero => exact Nat.one_pos
  | succ m ih => rw [resid, Nat.pow_succ]; split <;> omega

/-- The element of the limit with digit expansion `∑ d_i 2 ^ i`. -/
def ofDigits (d : Nat → Bool) : Lim where
  val := resid d
  lt := resid_lt d
  coh m := by
    have := resid_lt d m
    rw [resid]
    split
    · rw [Nat.add_mod_right, Nat.mod_eq_of_lt this]
    · rw [Nat.add_zero, Nat.mod_eq_of_lt this]

/-- The binary digits of an element of the limit. -/
def digits (x : Lim) (k : Nat) : Bool := (x.val (k + 1)).testBit k

theorem digits_ofDigits (d : Nat → Bool) : digits (ofDigits d) = d := by
  funext k
  have h := resid_lt d k
  show (resid d k + (if d k then 2 ^ k else 0)).testBit k = d k
  cases hd : d k
  · simpa using Nat.testBit_lt_two_pow h
  · simp only [↓reduceIte]
    rw [Nat.add_comm, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow h]; rfl

theorem ofDigits_digits (x : Lim) : ofDigits (digits x) = x := by
  apply Lim.ext; funext m
  show resid (digits x) m = x.val m
  induction m with
  | zero => have := x.lt 0; rw [Nat.pow_zero] at this; show 0 = _; omega
  | succ m ih =>
    have h1 := x.coh m
    have h2 := x.lt (m + 1)
    have hp := Nat.two_pow_pos m
    have h3 := bit_iff (x.val (m + 1)) m
    rw [Nat.mod_eq_of_lt h2] at h3
    rw [Nat.pow_succ] at h2
    rw [resid, ih, ← h1]
    show _ + (if (x.val (m + 1)).testBit m = true then 2 ^ m else 0) = _
    by_cases h : (x.val (m + 1)).testBit m = true
    · rw [ite_eq_left h]
      have := h3.1 h
      rw [Nat.mod_eq_sub_mod this, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [ite_eq_right h, Nat.add_zero]
      exact Nat.mod_eq_of_lt (Nat.lt_of_not_le fun h4 => h (h3.2 h4))

/-- **Bijection with the 2-adic integers**, given by digit expansions. -/
theorem digits_bijective : (∀ x y, digits x = digits y → x = y) ∧ ∀ d, ∃ x, digits x = d :=
  ⟨fun x y h => by rw [← ofDigits_digits x, h, ofDigits_digits],
    fun d => ⟨ofDigits d, digits_ofDigits d⟩⟩

/-- Every set of positions is the digit set of exactly one element. -/
theorem comprehension (S : Nat → Prop) : ∃ x : Lim, (∀ k, Digit mul (code k) x ↔ S k) ∧
    ∀ y : Lim, (∀ k, Digit mul (code k) y ↔ S k) → y = x := by
  classical
  refine ⟨ofDigits fun k => decide (S k), fun k => ?_, fun y hy => ?_⟩
  · rw [digit_iff (Nat.lt_succ_self k)]
    show digits (ofDigits fun k => decide (S k)) k = true ↔ _
    rw [digits_ofDigits]; simp
  · rw [← ofDigits_digits y]; congr 1; funext k
    rw [Bool.eq_iff_iff]
    exact ((digit_iff (Nat.lt_succ_self k) y).symm.trans (hy k)).trans (by simp)

/-! ### Where the finite tables stop: unbounded periods -/

/-- Left translations of the limit send codes to codes, or to the identity. -/
theorem mul_code_cases (x : Lim) (k : Nat) :
    (∃ t, k ≤ t ∧ mul x (code k) = code t) ∨ mul x (code k) = ofNat 0 := by
  have h : IsComp mul (mul x (code k)) (mul x (code k)) (mul x (code k)) := by
    rw [isComp_iff]
    apply Lim.ext; funext m
    have h1 := congrArg Fin.val (A.mul_comp (proj m x) (A.code m k) (A.code m k))
    rw [A.code_idem] at h1
    have e : ∀ u v : Lim, (comp u v).val m = (A.comp (proj m u) (proj m v)).val := by
      intro u v
      show 2 ^ m - 1 - dot (u.cm m) (v.cm m) = laverComp m (u.val m) (v.val m)
      unfold laverComp cmask cm
      rw [Nat.mod_eq_of_lt (u.lt m), Nat.mod_eq_of_lt (v.lt m)]
    rw [e]; exact h1
  rcases idem_cases h with ⟨t, ht⟩ | hid
  · left; refine ⟨t, ?_, ht⟩
    -- compare in width `t + k`
    have h1 : A.mul (proj (t + k) x) (A.code (t + k) k) = A.code (t + k) t :=
      congrArg (proj (t + k)) ht
    have h2 := A.act_unique (show t ≤ t + k by omega) h1
    have h3 := A.le_act (proj (t + k) x) k (by omega)
    omega
  · right; exact (isId_iff _).1 hid

/-- `x * (-2 ^ k)` is the identity exactly when every period of `x` divides `2 ^ k`. -/
theorem mul_code_eq_zero_iff (x : Lim) (k : Nat) :
    mul x (code k) = ofNat 0 ↔ ∀ m, per m (x.val m) ≤ 2 ^ k := by
  have coord : ∀ m, laverMul m (x.val m) ((code k).val m) = 0 ↔ per m (x.val m) ≤ 2 ^ k := by
    intro m
    obtain ⟨o, ho, hp⟩ := per_two_pow m (x.val m)
    rw [laverMul_eq_zero_iff, hp]
    show 2 ^ o ∣ 2 ^ m - 2 ^ min k m ↔ _
    have h0 : 2 ^ o ∣ 2 ^ m := Nat.pow_dvd_pow 2 ho
    have h1 : 2 ^ min k m ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (Nat.min_le_right _ _)
    have h2 := Nat.two_pow_pos (min k m)
    rw [Nat.pow_le_pow_iff_right (by omega)]
    constructor
    · intro h
      have h3 := Nat.dvd_sub h0 h
      have e : 2 ^ m - (2 ^ m - 2 ^ min k m) = 2 ^ min k m := by omega
      rw [e, Nat.pow_dvd_pow_iff_le_right (by omega)] at h3
      omega
    · intro h; exact Nat.dvd_sub h0 (Nat.pow_dvd_pow 2 (by omega))
  constructor
  · intro h m
    rw [← coord]
    have := congrArg (fun t => t.val m) h
    exact this.trans (Nat.zero_mod _)
  · intro h; apply Lim.ext; funext m
    show laverMul m (x.val m) ((code k).val m) = 0 % 2 ^ m
    rw [(coord m).2 (h m), Nat.zero_mod]

/-- **The exact boundary.**  The periods of `1` in the tables `A_m` are unbounded if and only if
no product `1 * (-2 ^ k)` in the limit is the identity.  Neither side is proved here. -/
theorem period_one_unbounded_iff :
    (∀ B, ∃ m, B < per m 1) ↔ ∀ k, mul (ofNat 1) (code k) ≠ ofNat 0 := by
  have e : ∀ m, per m ((ofNat 1).val m) = per m 1 := fun m => per_mod m 1
  constructor
  · intro h k h1
    obtain ⟨m, hm⟩ := h (2 ^ k)
    have := (mul_code_eq_zero_iff _ _).1 h1 m
    rw [e] at this; omega
  · intro h B
    apply Classical.byContradiction
    intro h1
    apply h B
    rw [mul_code_eq_zero_iff]
    intro m; rw [e]
    have h2 : ¬ B < per m 1 := fun h3 => h1 ⟨m, h3⟩
    have : B < 2 ^ B := Nat.lt_two_pow_self
    omega

end Lim
end LaverTablesTower
