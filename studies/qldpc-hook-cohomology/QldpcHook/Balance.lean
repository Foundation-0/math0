import QldpcHook.IntSum
import QldpcHook.Base.Depth

/-!
# The early/late weight

`eps D t` is `1` if round `t` is in the first half of the rounds `0, …, D-1`, `-1` if it is in the second
half, and `0` for the middle round of an odd depth.  Two facts drive the averaging argument: four gates
around a paired square have a nonnegative weight product, and the gates at a vertex that is busy in all
rounds but at most one have total weight between `-1` and `1`.
-/

namespace QldpcHook

open QldpcHolonomy FinGrp

/-- The third of the schedule that contains round `t`: early, middle or late. -/
def part (D t : Nat) : Fin 3 := if 2 * t + 1 < D then 0 else if 2 * t + 1 = D then 1 else 2

/-- The weight of a part. -/
def wt : Fin 3 → Int
  | 0 => 1
  | 1 => 0
  | 2 => -1

/-- The early/late weight of a round. -/
def eps (D t : Nat) : Int := wt (part D t)

theorem part_early {D t : Nat} (h : 2 * t + 1 < D) : part D t = 0 := by unfold part; simp only [h, ↓reduceIte]

theorem part_mid {D t : Nat} (h : 2 * t + 1 = D) : part D t = 1 := by
  subst h; unfold part; simp only [Nat.lt_irrefl, ↓reduceIte]

theorem part_late {D t : Nat} (h : D < 2 * t + 1) : part D t = 2 := by
  unfold part; simp only [Nat.lt_asymm h, (Nat.ne_of_lt h).symm, ↓reduceIte]

theorem part_mono {D t t' : Nat} (h : t ≤ t') : part D t ≤ part D t' := by
  have h2 : 2 * t + 1 ≤ 2 * t' + 1 := Nat.succ_le_succ (Nat.mul_le_mul_left 2 h)
  rcases Nat.lt_trichotomy (2 * t + 1) D with h1 | h1 | h1
  · rw [part_early h1]; exact Fin.zero_le _
  · rcases Nat.lt_or_eq_of_le (h1 ▸ h2 : D ≤ 2 * t' + 1) with h3 | h3
    · rw [part_mid h1, part_late h3]; decide
    · rw [part_mid h1, part_mid h3.symm]; decide
  · rw [part_late h1, part_late (Nat.lt_of_lt_of_le h1 h2)]; decide

theorem part_mid_unique {D t t' : Nat} (h : part D t = 1) (h' : part D t' = 1) : t = t' := by
  have key : ∀ t, part D t = 1 → 2 * t + 1 = D := by
    intro t h
    rcases Nat.lt_trichotomy (2 * t + 1) D with h1 | h1 | h1
    · rw [part_early h1] at h; exact absurd h (by decide)
    · exact h1
    · rw [part_late h1] at h; exact absurd h (by decide)
  exact Nat.eq_of_mul_eq_mul_left (by decide) (Nat.succ.inj ((key t h).trans (key t' h').symm))

theorem square_table : ∀ a b c d : Fin 3, (a ≤ b ∧ c ≤ d) ∨ (b ≤ a ∧ d ≤ c) → ¬ (a = 1 ∧ b = 1) →
    ¬ (c = 1 ∧ d = 1) → 0 ≤ (wt a + wt d) * (wt c + wt b) := by decide

/-- **Squares are nonnegative.**  Let `x, z` be the rounds of the X and the Z gate at one data qubit and
`x', z'` those at another.  If both qubits see the two gates in the same order, then
`(ε x + ε z')(ε x' + ε z) ≥ 0`. -/
theorem square_nonneg {D x z x' z' : Nat} (h : x ≠ z) (h' : x' ≠ z') (hs : x < z ↔ x' < z') :
    0 ≤ (eps D x + eps D z') * (eps D x' + eps D z) := by
  refine square_table _ _ _ _ ?_ (fun hm => h (part_mid_unique hm.1 hm.2))
    (fun hm => h' (part_mid_unique hm.1 hm.2))
  rcases Nat.lt_or_ge x z with h1 | h1
  · exact Or.inl ⟨part_mono (Nat.le_of_lt h1), part_mono (Nat.le_of_lt (hs.mp h1))⟩
  · exact Or.inr ⟨part_mono h1, part_mono (Nat.le_of_not_lt fun h2 => Nat.not_lt.mpr h1 (hs.mpr h2))⟩

/-! ## The weights of all rounds add up to zero -/

theorem isum_append {α : Type} (l r : List α) (f : α → Int) : isum (l ++ r) f = isum l f + isum r f := by
  induction l with
  | nil => exact (Int.zero_add _).symm
  | cons a l ih => show f a + isum (l ++ r) f = f a + isum l f + isum r f; rw [ih, Int.add_assoc]

theorem isum_range_succ (n : Nat) (f : Nat → Int) :
    isum (List.range (n + 1)) f = isum (List.range n) f + f n := by
  rw [List.range_succ, isum_append]
  show _ + (f n + 0) = _
  rw [Int.add_zero]

theorem isum_range_front (n : Nat) (f : Nat → Int) :
    isum (List.range (n + 1)) f = f 0 + isum (List.range n) fun t => f (t + 1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [isum_range_succ, ih, isum_range_succ, Int.add_assoc]

theorem eps_shift (D t : Nat) : eps (D + 2) (t + 1) = eps D t := by
  unfold eps
  refine congrArg wt ?_
  have e : 2 * (t + 1) + 1 = 2 * t + 1 + 2 := by rw [Nat.mul_succ, Nat.add_right_comm]
  rcases Nat.lt_trichotomy (2 * t + 1) D with h | h | h
  · rw [part_early h, part_early (by rw [e]; exact Nat.add_lt_add_right h 2)]
  · rw [part_mid h, part_mid (by rw [e, h])]
  · rw [part_late h, part_late (by rw [e]; exact Nat.add_lt_add_right h 2)]

theorem eps_total : ∀ D, isum (List.range D) (eps D) = 0
  | 0 => rfl
  | 1 => rfl
  | D + 2 => by
    rw [isum_range_succ, isum_range_front, isum_ext (eps_shift D), eps_total D]
    have h1 : eps (D + 2) 0 = 1 := by
      unfold eps; rw [part_early (show 2 * 0 + 1 < D + 2 from Nat.succ_lt_succ (Nat.succ_pos D))]; rfl
    have h2 : eps (D + 2) (D + 1) = -1 := by
      unfold eps
      rw [part_late (show D + 2 < 2 * (D + 1) + 1 by
        rw [Nat.two_mul]
        exact Nat.succ_lt_succ (Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
          (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le D)) _)))]; rfl
    rw [h1, h2]; rfl

/-! ## The weight at a vertex -/

section
variable {α : Type} [DecidableEq α]

/-- The total weight of the entries of `l` with property `P`, whose rounds are `f`. -/
def load (D : Nat) (l : List α) (P : α → Bool) (f : α → Nat) : Int :=
  isum l fun a => if P a = true then eps D (f a) else 0

theorem weighted_le {l : List α} (hn : l.Nodup) (P : α → Bool) (f : α → Nat) (D : Nat) (g : Nat → Int)
    (hg : ∀ i, 0 ≤ g i) (hD : ∀ a, a ∈ l → P a = true → f a < D)
    (hinj : ∀ a b, a ∈ l → b ∈ l → P a = true → P b = true → f a = f b → a = b) :
    (isum l fun a => if P a = true then g (f a) else 0) ≤ isum (List.range D) g := by
  have e : (isum l fun a => if P a = true then g (f a) else 0) =
      isum (List.range D) fun i => ((sum l fun a => ind (P a && decide (f a = i)) : Nat) : Int) * g i := by
    have e1 : ∀ i, ((sum l fun a => ind (P a && decide (f a = i)) : Nat) : Int) * g i =
        isum l fun a => (ind (P a && decide (f a = i)) : Int) * g i := fun i => by
      rw [isum_mul, isum_natCast]
    rw [isum_ext e1, isum_comm]
    refine isum_congr fun a ha => ?_
    cases hP : P a with
    | false =>
      refine (isum_eq_zero fun i _ => ?_).symm
      show ((0 : Nat) : Int) * _ = 0
      exact Int.zero_mul _
    | true =>
      rw [isum_single (nodup_range D) (List.mem_range.mpr (hD a ha hP))]
      · rw [decide_eq_true rfl]; exact (Int.one_mul _).symm
      · intro i _ hi
        rw [decide_eq_false fun h => hi h.symm]; exact Int.zero_mul _
  rw [e]
  refine isum_le fun i _ => ?_
  have h1 : (sum l fun a => ind (P a && decide (f a = i))) ≤ 1 := sum_ind_le_one hn _ fun a b ha hb h h' => by
    rw [Bool.and_eq_true_iff, decide_eq_true_iff] at h h'
    exact hinj a b ha hb h.1 h'.1 (h.2.trans h'.2.symm)
  refine Int.le_trans (Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr h1) (hg i)) ?_
  exact Int.le_of_eq (Int.one_mul _)

/-- If the entries with property `P` have different rounds below `D` and there are `n` of them, then
`n ≤ D` and the total weight is between `-(D - n)` and `D - n`. -/
theorem load_bound {l : List α} (hn : l.Nodup) (P : α → Bool) (f : α → Nat) (D : Nat)
    (hD : ∀ a, a ∈ l → P a = true → f a < D)
    (hinj : ∀ a b, a ∈ l → b ∈ l → P a = true → P b = true → f a = f b → a = b) :
    load D l P f + ((sum l fun a => ind (P a) : Nat) : Int) ≤ (D : Int) ∧
      ((sum l fun a => ind (P a) : Nat) : Int) ≤ (D : Int) + load D l P f := by
  have pos : ∀ i, 0 ≤ eps D i + 1 ∧ 0 ≤ 1 + -eps D i := by
    intro i; unfold eps; generalize part D i = c; revert c; decide
  have cnt : isum (List.range D) (fun _ => (1 : Int)) = D := by
    refine (isum_natCast (List.range D) fun _ => 1).trans ?_
    rw [sum_const, List.length_range, Nat.mul_one]
  have neg : ∀ (l : List Nat) (g : Nat → Int), isum l (fun i => -g i) = -isum l g := by
    intro l g
    induction l with
    | nil => rfl
    | cons a l ih => show -g a + isum l _ = -(g a + isum l g); rw [ih, Int.neg_add]
  constructor
  · have h := weighted_le hn P f D (fun i => eps D i + 1) (fun i => (pos i).1) hD hinj
    rw [isum_add, eps_total, cnt, Int.zero_add] at h
    refine Int.le_trans (Int.le_of_eq ?_) h
    unfold load
    rw [← isum_natCast, ← isum_add]
    refine isum_ext fun a => ?_
    cases P a
    · rfl
    · rfl
  · have h := weighted_le hn P f D (fun i => 1 + -eps D i) (fun i => (pos i).2) hD hinj
    rw [isum_add, neg, eps_total, cnt] at h
    have h := Int.add_le_add_right h (load D l P f)
    refine Int.le_trans (Int.le_of_eq ?_) (Int.le_trans h (Int.le_of_eq (congrArg (· + _) (Int.add_zero _))))
    unfold load
    rw [← isum_natCast, ← isum_add]
    refine isum_ext fun a => ?_
    cases P a
    · rfl
    · show (1 : Int) = 1 + -eps D (f a) + eps D (f a)
      rw [Int.add_assoc, Int.add_left_neg, Int.add_zero]

end

/-- The same for two families of gates at one vertex, with `m` and `n` members. -/
theorem vertex_bound {p q D m n : Nat} (P : Fin p → Bool) (R : Fin q → Bool) (f : Fin p → Nat) (g : Fin q → Nat)
    (hP : (sum (fins p) fun s => ind (P s)) = m) (hR : (sum (fins q) fun t => ind (R t)) = n)
    (hf : ∀ s, f s < D) (hg : ∀ t, g t < D)
    (if' : ∀ s s', P s = true → P s' = true → f s = f s' → s = s')
    (ig : ∀ t t', R t = true → R t' = true → g t = g t' → t = t')
    (hfg : ∀ s t, P s = true → R t = true → f s ≠ g t) :
    load D (fins p) P f + load D (fins q) R g + ((m + n : Nat) : Int) ≤ D ∧
      ((m + n : Nat) : Int) ≤ (D : Int) + (load D (fins p) P f + load D (fins q) R g) := by
  let l : List (Sum (Fin p) (Fin q)) := (fins p).map .inl ++ (fins q).map .inr
  let U : Sum (Fin p) (Fin q) → Bool := Sum.elim P R
  let h : Sum (Fin p) (Fin q) → Nat := Sum.elim f g
  have hl : l.Nodup := nodup_append (nodup_map (nodup_fins p) fun _ _ e => Sum.inl.inj e)
    (nodup_map (nodup_fins q) fun _ _ e => Sum.inr.inj e) fun a h1 h2 => by
      obtain ⟨s, _, rfl⟩ := List.mem_map.mp h1
      obtain ⟨t, _, e⟩ := List.mem_map.mp h2
      cases e
  have im : ∀ {β : Type} (r : List β) (φ : β → Sum (Fin p) (Fin q)) (F : Sum (Fin p) (Fin q) → Int),
      isum (r.map φ) F = isum r fun b => F (φ b) := by
    intro β r φ F
    induction r with
    | nil => rfl
    | cons b r ih => show F (φ b) + isum (r.map φ) F = _; rw [ih]; rfl
  have b := load_bound hl U h D
    (fun a _ _ => by cases a with
      | inl s => exact hf s
      | inr t => exact hg t)
    (fun a b _ _ ha hb e => by
      cases a with
      | inl s => cases b with
        | inl s' => exact congrArg _ (if' s s' ha hb e)
        | inr t => exact absurd e (hfg s t ha hb)
      | inr t => cases b with
        | inl s => exact absurd e.symm (hfg s t hb ha)
        | inr t' => exact congrArg _ (ig t t' ha hb e))
  have e1 : load D l U h = load D (fins p) P f + load D (fins q) R g := by
    unfold load; rw [isum_append, im, im]; rfl
  have e2 : (sum l fun a => ind (U a)) = m + n := by
    rw [sum_append, sum_map, sum_map, ← hP, ← hR]; rfl
  rwa [e1, e2] at b

theorem prod_nonpos {x y : Int} (h1 : x + y ≤ 1) (h2 : -1 ≤ x + y) : x * y ≤ 0 := by
  rcases Int.lt_trichotomy x 0 with hx | rfl | hx
  · refine Int.mul_nonpos_of_nonpos_of_nonneg (Int.le_of_lt hx) (Int.not_lt.mp fun hy => ?_)
    have hx : x ≤ -1 := Int.le_sub_one_of_lt hx
    have hy : y ≤ -1 := Int.le_sub_one_of_lt hy
    exact absurd (Int.le_trans h2 (Int.add_le_add hx hy)) (by decide)
  · rw [Int.zero_mul]; exact Int.le_refl 0
  · refine Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hx) (Int.not_lt.mp fun hy => ?_)
    exact absurd (Int.le_trans (Int.add_le_add (show 1 ≤ x from hx) (show 1 ≤ y from hy)) h1) (by decide)

/-- In an even depth a balanced set of gates has an even number of members. -/
theorem even_of_load_zero {α : Type} {D : Nat} (hD : D % 2 = 0) {l : List α} {P : α → Bool} {f : α → Nat}
    (h : load D l P f = 0) : (sum l fun a => ind (P a)) % 2 = 0 := by
  have e : load D l P f + ((sum l fun a => ind (P a) : Nat) : Int) =
      ((sum l fun a => ind (P a && decide (part D (f a) = 0)) * 2 : Nat) : Int) := by
    unfold load
    rw [← isum_natCast, ← isum_natCast, ← isum_add]
    refine isum_ext fun a => ?_
    have h1 : part D (f a) ≠ 1 := fun h => by
      rcases Nat.lt_trichotomy (2 * f a + 1) D with h1 | h1 | h1
      · rw [part_early h1] at h; exact absurd h (by decide)
      · rw [← h1, Nat.mul_add_mod] at hD; exact absurd hD (by decide)
      · rw [part_late h1] at h; exact absurd h (by decide)
    unfold eps
    generalize part D (f a) = c at h1
    generalize P a = b
    revert b c; decide
  rw [h, Int.zero_add, sum_mul] at e
  rw [Int.ofNat.inj e, Nat.mul_mod_left]

theorem load_const {α : Type} {D : Nat} {l : List α} {P : α → Bool} {f : α → Nat} {c : Fin 3}
    (h : ∀ a, a ∈ l → P a = true → part D (f a) = c) :
    load D l P f = ((sum l fun a => ind (P a) : Nat) : Int) * wt c := by
  unfold load
  rw [← isum_natCast, ← isum_mul]
  refine isum_congr fun a ha => ?_
  cases hP : P a with
  | false => exact (Int.zero_mul _).symm
  | true =>
    simp only [↓reduceIte]
    unfold eps
    rw [h a ha hP]; exact (Int.one_mul _).symm

end QldpcHook
