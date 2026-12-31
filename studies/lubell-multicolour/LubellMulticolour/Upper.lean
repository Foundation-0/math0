import LubellRigidity.Ramsey
/-!
# Families that split into `k` legal families: the upper bound

Fix a point `x`. A legal family of weight above one contains `{x}` or its complement. So in any
colouring with legal colour classes only the colours of these two sets can have weight above one,
however many colours there are.
-/

namespace LubellMulticolour

open LubellRigidity LubellRigidity.Frac

variable {n k : Nat}

/-- The members of `F` with colour `i`. -/
def cls (c : Sub n → Fin k) (F : List (Sub n)) (i : Fin k) : List (Sub n) :=
  F.filter fun X => decide (i = c X)

theorem mem_cls {c : Sub n → Fin k} {F : List (Sub n)} {i : Fin k} {X : Sub n} :
    X ∈ cls c F i ↔ X ∈ F ∧ i = c X :=
  List.mem_filter.trans (and_congr_right fun _ => decide_eq_true_iff)

/-- Every colour class of `c` on `F` is a legal family. -/
def LegalColouring (c : Sub n → Fin k) (F : List (Sub n)) : Prop := ∀ i, Legal (cls c F i)

/-- `F` splits into `k` legal families. -/
def Splits (k : Nat) (F : List (Sub n)) : Prop := ∃ c : Sub n → Fin k, LegalColouring c F

theorem LegalColouring.good {c : Sub n → Fin k} {F : List (Sub n)} (h : LegalColouring c F)
    (hF : F.Nodup) (i : Fin k) : Good (cls c F i) :=
  (h i).good (List.Pairwise.filter _ hF)

/-- **A heavy legal family meets every complementary pair `{x}`, `[n] \ {x}`.** -/
theorem heavy_meets {F : List (Sub n)} (hF : Good F) (h : fact n < tot wt F) (x : Fin n) :
    single x ∈ F ∨ cosingle x ∈ F := by
  obtain ⟨M, _, _, hs⟩ := rigidity hF h
  cases hx : M x with
  | true => exact Or.inl ((hs _).2 (mem_famM.2 (Or.inr (Or.inl ⟨x, hx, rfl⟩))))
  | false => exact Or.inr ((hs _).2 (mem_famM.2 (Or.inr (Or.inr ⟨x, hx, rfl⟩))))

/-- **At most two heavy colours.** Every colour of weight above one is the colour of `{x}` or the
colour of its complement. -/
theorem heavy_colour {c : Sub n → Fin k} {F : List (Sub n)} (hF : F.Nodup)
    (hc : LegalColouring c F) (x : Fin n) {i : Fin k} (h : 1 < lubell (cls c F i)) :
    i = c (single x) ∨ i = c (cosingle x) := by
  rw [rep_lt (fact_pos n) (rep_one _) (lubell_rep _)] at h
  exact (heavy_meets (hc.good hF i) h x).imp (fun m => (mem_cls.1 m).2) fun m => (mem_cls.1 m).2

/-- The share of colour `i` in the bound. -/
def share (c : Sub n → Fin k) (x : Fin n) (i : Fin k) : Nat :=
  fact n + ((decide (i = c (single x))).toNat * excess n +
    (decide (i = c (cosingle x))).toNat * excess n)

theorem cls_le_share {c : Sub n → Fin k} {F : List (Sub n)} (hF : F.Nodup)
    (hc : LegalColouring c F) (x : Fin n) (i : Fin k) : tot wt (cls c F i) ≤ share c x i := by
  unfold share
  by_cases h : fact n < tot wt (cls c F i)
  · refine Nat.le_trans (tot_le_max (hc.good hF i)) (Nat.add_le_add_left ?_ _)
    rcases heavy_meets (hc.good hF i) h x with m | m
    · rw [decide_eq_true (mem_cls.1 m).2]
      exact Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm) (Nat.le_add_right _ _)
    · rw [decide_eq_true (mem_cls.1 m).2]
      exact Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm) (Nat.le_add_left _ _)
  · exact Nat.le_trans (Nat.le_of_not_lt h) (Nat.le_add_right _ _)

theorem tot_share (c : Sub n → Fin k) (x : Fin n) :
    tot (share c x) (List.finRange k) = k * fact n + 2 * excess n := by
  have hp : ∀ j : Fin k, tot (fun i => (decide (i = j)).toNat * excess n) (List.finRange k) = excess n :=
    fun j => tot_point (fun _ => excess n) j (List.nodup_finRange k) (List.mem_finRange j)
  show tot (fun i => fact n + (_ + _)) _ = _
  rw [tot_add, tot_add, tot_const, List.length_finRange, hp, hp, Nat.two_mul]

theorem tot_cls (c : Sub n → Fin k) (F : List (Sub n)) :
    tot (fun i => tot wt (cls c F i)) (List.finRange k) = tot wt F := tot_colour c wt F

theorem tot_le_multi {c : Sub n → Fin k} {F : List (Sub n)} (hF : F.Nodup)
    (hc : LegalColouring c F) (x : Fin n) : tot wt F ≤ k * fact n + 2 * excess n := by
  rw [← tot_cls c F, ← tot_share c x]
  exact tot_le fun i _ => cls_le_share hF hc x i

/-- The number `k + a / C(n, 2)`. -/
def bound (n k a : Nat) : Frac := (OfNat.ofNat k : Frac) + ⟨a, choose n 2⟩

theorem choose_pos_of_le {m j : Nat} (h : j ≤ m) : 0 < choose m j := by
  have := choose_pos (p := j) (q := m - j)
  rwa [Nat.add_sub_of_le h] at this

theorem rep_bound (hn : 2 ≤ n) (k a : Nat) : Rep (fact n) (bound n k a) (k * fact n + a * excess n) := by
  refine (rep_nat _ k).add ⟨choose_pos_of_le hn, ?_⟩
  have h := (rep_choose hn).2
  have h' : 1 * fact n = excess n * choose n 2 := h
  show a * fact n = a * excess n * choose n 2
  rw [Nat.mul_assoc, ← h', Nat.one_mul]

/-- **Upper bound for `k` colours.** For `n ≥ 4` a family that splits into `k` legal families has
Lubell weight at most `k + 2 / C(n, 2)`. -/
theorem multicolour_upper (hn : 4 ≤ n) {F : List (Sub n)} (hF : F.Nodup) (h : Splits k F) :
    lubell F ≤ bound n k 2 := by
  obtain ⟨c, hc⟩ := h
  rw [rep_le (fact_pos n) (lubell_rep F) (rep_bound (Nat.le_trans (by decide) hn) k 2)]
  exact tot_le_multi hF hc ⟨0, Nat.lt_of_lt_of_le (by decide) hn⟩

/-! ## Equality cases -/

theorem eq_of_tot_eq {α : Type} {f g : α → Nat} : ∀ {l : List α}, (∀ x, x ∈ l → f x ≤ g x) →
    tot f l = tot g l → ∀ x, x ∈ l → f x = g x
  | [], _, _, _, hx => absurd hx List.not_mem_nil
  | y :: l, h, e, x, hx => by
    have h1 := h y List.mem_cons_self
    have h2 : tot f l ≤ tot g l := tot_le fun z hz => h z (List.mem_cons_of_mem y hz)
    have e' : f y + tot f l = g y + tot g l := e
    have e1 : f y = g y := by
      refine Nat.le_antisymm h1 (Nat.le_of_not_lt fun hlt => ?_)
      exact Nat.ne_of_lt (Nat.add_lt_add_of_lt_of_le hlt h2) e'
    rcases List.mem_cons.1 hx with rfl | hx
    · exact e1
    · rw [e1] at e'
      exact eq_of_tot_eq (fun z hz => h z (List.mem_cons_of_mem y hz)) (Nat.add_left_cancel e') x hx

theorem single_mem_famM {M : Sub n} (h1 : 2 ≤ card M) (h2 : card M + 2 ≤ n) {x : Fin n}
    (h : single x ∈ famM M) : M x = true := by
  rcases mem_famM.1 h with e | ⟨y, hy, e⟩ | ⟨y, _, e⟩
  · rw [← e, card_single] at h1; exact absurd h1 (by decide)
  · rw [single_inj e]; exact hy
  · have h3 := card_cosingle y
    rw [← e, card_single] at h3
    have h4 := Nat.le_trans (Nat.le_trans (Nat.add_le_add_right h1 2) h2) (Nat.le_of_eq h3.symm)
    exact absurd h4 (by decide)

/-- **Equality cases.** If the bound `k + 2 / C(n, 2)` is attained, then two different colours carry
`F_M` and `F_N`, where `N` is the complement of `M` and `|M|` is `2` or `n - 2`, and every other
colour class has weight exactly one. -/
theorem multicolour_equality (hn : 4 ≤ n) {c : Sub n → Fin k} {F : List (Sub n)} (hF : F.Nodup)
    (hc : LegalColouring c F) (h : lubell F ≈ bound n k 2) :
    ∃ (a b : Fin k) (M : Sub n), a ≠ b ∧ (card M = 2 ∨ card M + 2 = n) ∧
      Same (cls c F a) (famM M) ∧ Same (cls c F b) (famM (compl M)) ∧
      ∀ i, i ≠ a → i ≠ b → lubell (cls c F i) ≈ 1 := by
  have h2n : 2 ≤ n := Nat.le_trans (by decide) hn
  rw [rep_equiv (fact_pos n) (lubell_rep F) (rep_bound h2n k 2)] at h
  let x : Fin n := ⟨0, Nat.lt_of_lt_of_le (by decide) hn⟩
  have key : ∀ i, tot wt (cls c F i) = share c x i := fun i =>
    eq_of_tot_eq (fun j _ => cls_le_share hF hc x j)
      (by rw [tot_share c x]; exact (tot_cls c F).trans h) i (List.mem_finRange i)
  have hab : c (single x) ≠ c (cosingle x) := by
    intro e
    have h1 := key (c (single x))
    have h3 := tot_le_max (hc.good hF (c (single x)))
    unfold share at h1
    rw [decide_eq_true rfl, decide_eq_true e] at h1
    rw [h1] at h3
    have h4 := Nat.le_of_add_le_add_left h3
    have h5 : excess n + excess n ≤ excess n := by
      rw [show true.toNat = 1 from rfl, Nat.one_mul] at h4; exact h4
    exact absurd h5 (Nat.not_le.2 (Nat.lt_add_of_pos_right (excess_pos n)))
  have ka : tot wt (cls c F (c (single x))) = fact n + excess n := by
    rw [key]; unfold share
    rw [decide_eq_true rfl, decide_eq_false hab, show true.toNat = 1 from rfl, Nat.one_mul,
      show false.toNat = 0 from rfl, Nat.zero_mul, Nat.add_zero]
  have kb : tot wt (cls c F (c (cosingle x))) = fact n + excess n := by
    rw [key]; unfold share
    rw [decide_eq_true rfl, decide_eq_false (Ne.symm hab), show true.toNat = 1 from rfl, Nat.one_mul,
      show false.toNat = 0 from rfl, Nat.zero_mul, Nat.zero_add]
  have toFam : ∀ i, tot wt (cls c F i) = fact n + excess n →
      ∃ M : Sub n, (card M = 2 ∨ card M + 2 = n) ∧ Same (cls c F i) (famM M) := fun i e =>
    (lubell_eq_max_iff hn (hc.good hF i).nodup (hc i)).1
      ((rep_equiv (fact_pos n) (lubell_rep _) (rep_max hn)).2 e)
  obtain ⟨M, hM, sM⟩ := toFam _ ka
  obtain ⟨N, hN, sN⟩ := toFam _ kb
  have e : N = compl M := funext fun y => by
    show N y = !M y
    cases hy : M y with
    | true =>
      cases hy' : N y with
      | false => rfl
      | true =>
        have m1 := (mem_cls.1 ((sM _).2 (mem_famM.2 (Or.inr (Or.inl ⟨y, hy, rfl⟩))))).2
        have m2 := (mem_cls.1 ((sN _).2 (mem_famM.2 (Or.inr (Or.inl ⟨y, hy', rfl⟩))))).2
        exact absurd (m1.trans m2.symm) hab
    | false =>
      cases hy' : N y with
      | true => rfl
      | false =>
        have m1 := (mem_cls.1 ((sM _).2 (mem_famM.2 (Or.inr (Or.inr ⟨y, hy, rfl⟩))))).2
        have m2 := (mem_cls.1 ((sN _).2 (mem_famM.2 (Or.inr (Or.inr ⟨y, hy', rfl⟩))))).2
        exact absurd (m1.trans m2.symm) hab
  refine ⟨_, _, M, hab, hM, sM, e ▸ sN, fun i h1 h2 => ?_⟩
  rw [rep_equiv (fact_pos n) (lubell_rep _) (rep_one _), key]
  unfold share
  rw [decide_eq_false h1, decide_eq_false h2]
  show fact n + (0 * _ + 0 * _) = _
  rw [Nat.zero_mul]; rfl

/-- **Density form.** A family of weight above `k + 2 / C(n, 2)` without the empty and full sets
contains a one-coloured forbidden triple in every colouring with `k` colours. -/
theorem density_ramsey (hn : 4 ≤ n) {F : List (Sub n)} (hF : F.Nodup) (h0 : empty n ∉ F)
    (h1 : full n ∉ F) (h : bound n k 2 < lubell F) (c : Sub n → Fin k) :
    ¬ ∀ i, NoTriple (cls c F i) := by
  intro hc
  have : Splits k F := ⟨c, fun i => Good.legal
    { nodup := List.Pairwise.filter _ hF
      pos := fun X hX => ne_empty_iff.1 fun e => h0 (e ▸ (mem_cls.1 hX).1)
      copos := fun X hX => ne_full_iff.1 fun e => h1 (e ▸ (mem_cls.1 hX).1)
      tri := hc i }⟩
  exact Nat.not_le.2 h (multicolour_upper hn hF this)

end LubellMulticolour
