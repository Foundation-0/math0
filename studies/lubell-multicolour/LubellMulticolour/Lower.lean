import LubellMulticolour.Upper
/-!
# Families that attain the bound

The two heavy classes are `F_M` and `F_N` with `|M| = 2` and `N` the complement of `M`. Together they
use all singletons, all co-singletons, `M` and `N`. Full layers of size `3, …, k` are added.
-/

namespace LubellMulticolour

open LubellRigidity LubellRigidity.Frac

variable {n k : Nat}

/-! ## Full layers -/

theorem choose_zero (m : Nat) : choose m 0 = 1 := by cases m <;> rfl

theorem count_subsOf : ∀ {l : List (Fin n)}, l.Nodup → ∀ j,
    tot (fun X => (decide (card X = j)).toNat) (subsOf l) = choose l.length j
  | [], _, 0 => by
    show (decide (card (empty n) = 0)).toNat + 0 = 1
    rw [decide_eq_true card_empty]; rfl
  | [], _, j + 1 => by
    show (decide (card (empty n) = j + 1)).toNat + 0 = 0
    rw [decide_eq_false fun e => Nat.succ_ne_zero j (e.symm.trans card_empty)]; rfl
  | x :: l, h, j => by
    have hn := List.nodup_cons.1 h
    have hx : ∀ {X : Sub n}, X ∈ subsOf l → X x = false := fun {X} hX => by
      cases hXx : X x with
      | false => rfl
      | true => exact absurd (supp_subsOf hX x hXx) hn.1
    show tot _ (subsOf l ++ _) = _
    rw [tot_append, tot_map, count_subsOf hn.2 j]
    cases j with
    | zero =>
      rw [tot_eq_zero fun X hX => by
        rw [card_insert (hx hX), decide_eq_false (Nat.succ_ne_zero _)]; rfl, choose_zero, choose_zero]
    | succ j =>
      rw [tot_congr (g := fun X => (decide (card X = j)).toNat) fun X hX => by
        rw [card_insert (hx hX)]
        by_cases e : card X = j
        · rw [decide_eq_true e, decide_eq_true (congrArg (· + 1) e)]
        · rw [decide_eq_false e, decide_eq_false fun e' => e (Nat.succ.inj e')],
        count_subsOf hn.2 j, Nat.add_comm]
      rfl

/-- All sets of size `j`. -/
def layer (n j : Nat) : List (Sub n) := (allSubs n).filter fun X => decide (card X = j)

theorem mem_layer {j : Nat} {X : Sub n} : X ∈ layer n j ↔ card X = j :=
  List.mem_filter.trans ⟨fun h => of_decide_eq_true h.2, fun h => ⟨mem_allSubs X, decide_eq_true h⟩⟩

theorem nodup_layer (j : Nat) : (layer n j).Nodup :=
  List.Pairwise.filter _ (nodup_subsOf (List.nodup_finRange n))

theorem tot_layer {j : Nat} (hj : j ≤ n) : tot wt (layer n j) = fact n := by
  have h1 := count_subsOf (List.nodup_finRange n) j
  rw [List.length_finRange] at h1
  unfold layer
  rw [tot_filter, tot_congr (g := fun X => fact j * fact (n - j) * (decide (card X = j)).toNat)
    fun X _ => by
      by_cases e : card X = j
      · rw [wt_eq, e, Nat.mul_comm]
      · rw [decide_eq_false e]; show 0 * _ = _ * 0; rw [Nat.zero_mul, Nat.mul_zero],
    tot_mul]
  show _ * tot _ (subsOf _) = _
  rw [h1, Nat.mul_comm]
  have := (rep_choose hj).2
  exact ((Nat.one_mul _).symm.trans (this.trans (Nat.mul_comm _ _))).symm

/-- The layers of size `3, …, m + 2`. -/
def layers (n : Nat) : Nat → List (Sub n)
  | 0 => []
  | m + 1 => layer n (m + 3) ++ layers n m

theorem mem_layers {X : Sub n} : ∀ {m : Nat}, X ∈ layers n m ↔ 3 ≤ card X ∧ card X ≤ m + 2
  | 0 => ⟨fun h => absurd h List.not_mem_nil, fun h => absurd (Nat.le_trans h.1 h.2) (by decide)⟩
  | m + 1 => by
    refine List.mem_append.trans ⟨fun h => ?_, fun h => ?_⟩
    · rcases h with h | h
      · rw [mem_layer.1 h]; exact ⟨Nat.le_add_left 3 m, Nat.le_refl _⟩
      · have := mem_layers.1 h; exact ⟨this.1, Nat.le_succ_of_le this.2⟩
    · by_cases e : card X = m + 3
      · exact Or.inl (mem_layer.2 e)
      · exact Or.inr (mem_layers.2 ⟨h.1, Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h.2 e)⟩)

theorem nodup_layers : ∀ m, (layers n m).Nodup
  | 0 => List.Pairwise.nil
  | m + 1 => List.nodup_append.2 ⟨nodup_layer _, nodup_layers m, fun X hX Y hY e => by
      have h1 := mem_layer.1 hX
      have h2 := (mem_layers.1 hY).2
      rw [← e, h1] at h2
      exact absurd h2 (Nat.not_le.2 (Nat.lt_succ_self _))⟩

theorem tot_layers : ∀ m, m + 2 ≤ n → tot wt (layers n m) = m * fact n
  | 0, _ => (Nat.zero_mul _).symm
  | m + 1, h => by
    show tot wt (_ ++ _) = _
    rw [tot_append, tot_layer h, tot_layers m (Nat.le_of_succ_le h), Nat.succ_mul, Nat.add_comm]

/-! ## The two heavy classes -/

theorem cosingle_mem_famM {M : Sub n} (h1 : 2 ≤ card M) (h2 : card M + 2 ≤ n) {x : Fin n}
    (h : cosingle x ∈ famM M) : M x = false := by
  have h3 := card_cosingle x
  rcases mem_famM.1 h with e | ⟨y, _, e⟩ | ⟨y, hy, e⟩
  · rw [e] at h3
    have := Nat.le_trans h2 (Nat.le_of_eq h3.symm)
    exact absurd (Nat.le_of_add_le_add_left this) (by decide)
  · rw [e, card_single] at h3
    have h4 := Nat.le_trans (Nat.le_trans (Nat.add_le_add_right h1 2) h2) (Nat.le_of_eq h3.symm)
    exact absurd h4 (by decide)
  · have := congrArg compl e
    unfold cosingle at this
    rw [compl_compl, compl_compl] at this
    rw [single_inj this]; exact hy

theorem famM_disjoint {M : Sub n} (h1 : 2 ≤ card M) (h2 : card M + 2 ≤ n) {X : Sub n}
    (hX : X ∈ famM M) (hY : X ∈ famM (compl M)) : False := by
  have e := card_compl M
  have h1' : 2 ≤ card (compl M) :=
    Nat.le_of_add_le_add_left (a := card M) (Nat.le_trans h2 (Nat.le_of_eq e.symm))
  have h2' : card (compl M) + 2 ≤ n := by
    refine Nat.le_trans (Nat.add_le_add_left h1 _) (Nat.le_of_eq ?_)
    rw [Nat.add_comm]; exact e
  have flip : ∀ x, compl M x = !M x := fun _ => rfl
  rcases mem_famM.1 hX with rfl | ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
  · rcases mem_famM.1 hY with e | ⟨y, _, e⟩ | ⟨y, _, e⟩
    · obtain ⟨x, hx⟩ := exists_mem_of_card (Nat.le_of_succ_le h1)
      have h3 := congrFun e x
      rw [flip, hx] at h3; exact absurd h3 (by decide)
    · rw [e, card_single] at h1; exact absurd h1 (by decide)
    · have h3 := card_cosingle y
      rw [← e] at h3
      have := Nat.le_trans h2 (Nat.le_of_eq h3.symm)
      exact absurd (Nat.le_of_add_le_add_left this) (by decide)
  · have := single_mem_famM h1' h2' hY
    rw [flip, hx] at this; exact absurd this (by decide)
  · have := cosingle_mem_famM h1' h2' hY
    rw [flip, hx] at this; exact absurd this (by decide)

/-- `F_N` without the set `N`. -/
def sides (N : Sub n) : List (Sub n) := (famM N).filter fun X => !decide (X = N)

theorem tot_sides {N : Sub n} (h1 : 2 ≤ card N) (h2 : card N + 2 ≤ n) : tot wt (sides N) = fact n := by
  have h := tot_remove wt (famM_good h1 h2).nodup (mem_famM.2 (Or.inl rfl) : N ∈ famM N)
  rw [tot_famM (Nat.le_of_succ_le h1), Nat.add_comm] at h
  exact (Nat.add_left_cancel h).symm

/-- A member of `F_N` other than `N` has size `1` or `n - 1`. -/
theorem card_sides {N X : Sub n} (h : X ∈ sides N) : card X = 1 ∨ card X + 1 = n := by
  have h := mem_remove.1 h
  rcases mem_famM.1 h.1 with e | ⟨x, _, rfl⟩ | ⟨x, _, rfl⟩
  · exact absurd e h.2
  · exact Or.inl (card_single x)
  · exact Or.inr (card_cosingle x)

/-! ## The colouring -/

theorem legal_mono {F G : List (Sub n)} (h : Legal F) (hs : ∀ X, X ∈ G → X ∈ F) : Legal G := by
  refine ⟨fun k => h.1 (hs _ k), fun k => h.2.1 (hs _ k), ?_⟩
  rintro ⟨A, hA, B, hB, C, hC, r⟩
  exact h.2.2 ⟨A, hs A hA, B, hs B hB, C, hs C hC, r⟩

theorem legal_of_card {G : List (Sub n)} {m : Nat} (h1 : 1 ≤ m) (h2 : m + 1 ≤ n)
    (h : ∀ X, X ∈ G → card X = m) : Legal G := by
  refine ⟨fun k => ?_, fun k => ?_, ?_⟩
  · have := h _ k; rw [card_empty] at this; rw [← this] at h1; exact absurd h1 (by decide)
  · have := h _ k; rw [card_full] at this
    exact absurd h2 (Nat.not_le.2 (Nat.lt_succ_of_le (Nat.le_of_eq this)))
  · rintro ⟨A, hA, B, hB, _, _, hlt, _⟩
    exact absurd ((h A hA).trans (h B hB).symm) (Nat.ne_of_lt hlt.card_lt)

/-- The colour as a number: full layers get the colours from `2` on, `F_M` gets `0`. -/
def tone (M : Sub n) (j : Nat) (X : Sub n) : Nat :=
  if 3 ≤ card X ∧ card X ≤ j + 2 then card X - 1
  else if (famM M).any (fun Y => decide (X = Y)) = true then 0 else 1

theorem tone_lt (M : Sub n) (j : Nat) (X : Sub n) : tone M j X < j + 2 := by
  unfold tone
  split
  · next h =>
    exact Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.lt_of_lt_of_le (by decide) h.1) Nat.one_pos) h.2
  · split
    · exact Nat.succ_pos _
    · exact Nat.succ_lt_succ (Nat.succ_pos _)

theorem any_famM {M X : Sub n} : (famM M).any (fun Y => decide (X = Y)) = true ↔ X ∈ famM M :=
  List.any_eq_true.trans ⟨fun ⟨_, h, e⟩ => (of_decide_eq_true e) ▸ h, fun h => ⟨X, h, decide_eq_true rfl⟩⟩

theorem splits_stack {M : Sub n} (h1 : 2 ≤ card M) (h2 : card M + 2 ≤ n) {j : Nat} (hj : j + 3 ≤ n)
    {T : List (Sub n)} (hT : ∀ X, X ∈ T → X ∈ famM (compl M)) :
    Splits (j + 2) (famM M ++ (T ++ layers n j)) := by
  refine ⟨fun X => ⟨tone M j X, tone_lt M j X⟩, fun i => ?_⟩
  have e := card_compl M
  have h1' : 2 ≤ card (compl M) :=
    Nat.le_of_add_le_add_left (a := card M) (Nat.le_trans h2 (Nat.le_of_eq e.symm))
  have h2' : card (compl M) + 2 ≤ n := by
    refine Nat.le_trans (Nat.add_le_add_left h1 _) (Nat.le_of_eq ?_)
    rw [Nat.add_comm]; exact e
  have get : ∀ X, X ∈ cls (fun X => (⟨tone M j X, tone_lt M j X⟩ : Fin (j + 2)))
      (famM M ++ (T ++ layers n j)) i →
      (3 ≤ card X ∧ card X ≤ j + 2 ∧ i.1 = card X - 1) ∨ (X ∈ famM M ∧ i.1 = 0) ∨
        (X ∈ famM (compl M) ∧ i.1 = 1) := by
    intro X hX
    obtain ⟨hX, hi⟩ := mem_cls.1 hX
    have hi : i.1 = tone M j X := congrArg Fin.val hi
    unfold tone at hi
    split at hi
    · next h => exact Or.inl ⟨h.1, h.2, hi⟩
    · next h =>
      split at hi
      · next h' => exact Or.inr (Or.inl ⟨any_famM.1 h', hi⟩)
      · next h' =>
        refine Or.inr (Or.inr ⟨?_, hi⟩)
        rcases List.mem_append.1 hX with hX | hX
        · exact absurd (any_famM.2 hX) h'
        · rcases List.mem_append.1 hX with hX | hX
          · exact hT X hX
          · exact absurd (mem_layers.1 hX) h
  have big : ∀ {c : Nat}, 3 ≤ c → c - 1 ≠ 0 ∧ c - 1 ≠ 1 := fun {c} h => by
    obtain ⟨d, rfl⟩ : ∃ d, c = d + 3 := ⟨c - 3, (Nat.sub_add_cancel h).symm⟩
    exact ⟨Nat.succ_ne_zero _, fun e => Nat.succ_ne_zero d (Nat.succ.inj e)⟩
  by_cases i0 : i.1 = 0
  · refine legal_mono (famM_good h1 h2).legal fun X hX => ?_
    rcases get X hX with ⟨h, _, k⟩ | ⟨h, _⟩ | ⟨_, k⟩
    · exact absurd (k.symm.trans i0) (big h).1
    · exact h
    · rw [i0] at k; exact absurd k (by decide)
  by_cases i1 : i.1 = 1
  · refine legal_mono (famM_good h1' h2').legal fun X hX => ?_
    rcases get X hX with ⟨h, _, k⟩ | ⟨_, k⟩ | ⟨h, _⟩
    · exact absurd (k.symm.trans i1) (big h).2
    · exact absurd k i0
    · exact h
  · refine legal_of_card (m := i.1 + 1) (Nat.succ_pos _)
      (Nat.le_trans (Nat.succ_le_succ i.2) hj) fun X hX => ?_
    rcases get X hX with ⟨h, _, k⟩ | ⟨_, k⟩ | ⟨_, k⟩
    · rw [k, Nat.sub_add_cancel (Nat.le_trans (by decide) h)]
    · exact absurd k i0
    · exact absurd k i1

theorem stack_nodup {M : Sub n} (hM : card M = 2) (hn : 4 ≤ n) {j : Nat} (hj : j + 4 ≤ n)
    {T : List (Sub n)} (hT : ∀ X, X ∈ T → X ∈ famM (compl M)) (hd : T.Nodup)
    (hl : ∀ X, X ∈ T → X ∉ layers n j) : (famM M ++ (T ++ layers n j)).Nodup := by
  have h1 : 2 ≤ card M := Nat.le_of_eq hM.symm
  have h2 : card M + 2 ≤ n := by rw [hM]; exact hn
  refine List.nodup_append.2 ⟨(famM_good h1 h2).nodup, List.nodup_append.2 ⟨hd, nodup_layers j,
    fun X hX Y hY e => hl X hX (e ▸ hY)⟩, fun X hX Y hY e => ?_⟩
  rw [← e] at hY
  rcases List.mem_append.1 hY with hY | hY
  · exact famM_disjoint h1 h2 hX (hT X hY)
  · have h3 := mem_layers.1 hY
    rcases mem_famM.1 hX with e | ⟨x, _, e⟩ | ⟨x, _, e⟩
    · rw [e, hM] at h3; exact absurd h3.1 (by decide)
    · rw [e, card_single] at h3; exact absurd h3.1 (by decide)
    · have h4 := card_cosingle x
      rw [← e] at h4
      have h5 := Nat.le_trans hj (Nat.le_trans (Nat.le_of_eq h4.symm) (Nat.succ_le_succ h3.2))
      exact absurd (Nat.le_of_add_le_add_left (show j + 4 ≤ j + 3 from h5)) (by decide)

theorem sides_not_layer {N X : Sub n} {j : Nat} (hj : j + 4 ≤ n) (h : X ∈ sides N) :
    X ∉ layers n j := by
  intro hl
  have h3 := mem_layers.1 hl
  rcases card_sides h with e | e
  · rw [e] at h3; exact absurd h3.1 (by decide)
  · have h5 := Nat.le_trans hj (Nat.le_trans (Nat.le_of_eq e.symm) (Nat.succ_le_succ h3.2))
    exact absurd (Nat.le_of_add_le_add_left (show j + 4 ≤ j + 3 from h5)) (by decide)

theorem compl_card {M : Sub n} (hM : card M = 2) (hn : 4 ≤ n) :
    2 ≤ card (compl M) ∧ card (compl M) + 2 = n := by
  have e := card_compl M
  rw [hM, Nat.add_comm] at e
  exact ⟨Nat.le_of_add_le_add_right (b := 2) (Nat.le_trans hn (Nat.le_of_eq e.symm)), e⟩

/-- **The bound is attained** with `k = 2` for `n ≥ 4`, and with `3 ≤ k ≤ n - 3`. -/
theorem multicolour_attained (hn : 4 ≤ n) (h2k : 2 ≤ k) (hk : k = 2 ∨ k + 3 ≤ n) :
    ∃ F : List (Sub n), F.Nodup ∧ Splits k F ∧ lubell F ≈ bound n k 2 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, (Nat.sub_add_cancel h2k).symm⟩
  have hM := card_initial (n := n) 2 (Nat.le_trans (by decide) hn)
  have h1 : 2 ≤ card (initial n 2) := Nat.le_of_eq hM.symm
  have h2 : card (initial n 2) + 2 ≤ n := by rw [hM]; exact hn
  obtain ⟨c1, c2⟩ := compl_card hM hn
  have hj : j = 0 ∨ j + 5 ≤ n := hk.imp (fun e => Nat.add_right_cancel (e.trans (Nat.zero_add 2).symm)) id
  have hj4 : j + 4 ≤ n := by
    rcases hj with rfl | h
    · exact hn
    · exact Nat.le_of_succ_le h
  refine ⟨famM (initial n 2) ++ (famM (compl (initial n 2)) ++ layers n j), ?_,
    splits_stack h1 h2 (Nat.le_of_succ_le hj4) fun _ h => h, ?_⟩
  · refine stack_nodup hM hn hj4 (fun _ h => h) (famM_good c1 (Nat.le_of_eq c2)).nodup fun X hX hl => ?_
    by_cases e : X = compl (initial n 2)
    · have h3 := mem_layers.1 hl
      rcases hj with rfl | h
      · exact absurd (Nat.le_trans h3.1 h3.2) (by decide)
      · rw [e] at h3
        have h5 := Nat.le_trans h (Nat.le_trans (Nat.le_of_eq c2.symm) (Nat.add_le_add_right h3.2 2))
        exact absurd (Nat.le_of_add_le_add_left (show j + 5 ≤ j + 4 from h5)) (by decide)
    · exact sides_not_layer hj4 (mem_remove.2 ⟨hX, e⟩) hl
  · rw [rep_equiv (fact_pos n) (lubell_rep _) (rep_bound (Nat.le_trans (by decide) hn) _ 2),
      tot_append, tot_append, tot_famM (Nat.le_of_succ_le h1), tot_famM (Nat.le_of_succ_le c1),
      tot_layers j (Nat.le_trans (Nat.add_le_add_left (by decide) j) hj4), wt_compl,
      wt_of_pair (Or.inl hM), Nat.add_mul]
    lin []

/-- With `k = n - 2` colours the weight `k + 1 / C(n, 2)` is reached. -/
theorem next_attained (hn : 4 ≤ n) (hk : k + 2 = n) :
    ∃ F : List (Sub n), F.Nodup ∧ Splits k F ∧ lubell F ≈ bound n k 1 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, (Nat.sub_add_cancel
    (Nat.le_of_add_le_add_right (b := 2) (Nat.le_trans hn (Nat.le_of_eq hk.symm)))).symm⟩
  have hM := card_initial (n := n) 2 (Nat.le_trans (by decide) hn)
  have h1 : 2 ≤ card (initial n 2) := Nat.le_of_eq hM.symm
  have h2 : card (initial n 2) + 2 ≤ n := by rw [hM]; exact hn
  obtain ⟨c1, c2⟩ := compl_card hM hn
  have hj4 : j + 4 ≤ n := Nat.le_of_eq hk
  have hT : ∀ X, X ∈ sides (compl (initial n 2)) → X ∈ famM (compl (initial n 2)) :=
    fun _ h => (mem_remove.1 h).1
  refine ⟨famM (initial n 2) ++ (sides (compl (initial n 2)) ++ layers n j), ?_,
    splits_stack h1 h2 (Nat.le_of_succ_le hj4) hT, ?_⟩
  · exact stack_nodup hM hn hj4 hT (List.Pairwise.filter _ (famM_good c1 (Nat.le_of_eq c2)).nodup)
      fun X hX => sides_not_layer hj4 hX
  · rw [rep_equiv (fact_pos n) (lubell_rep _) (rep_bound (Nat.le_trans (by decide) hn) _ 1),
      tot_append, tot_append, tot_famM (Nat.le_of_succ_le h1), tot_sides c1 (Nat.le_of_eq c2),
      tot_layers j (Nat.le_trans (Nat.add_le_add_left (by decide) j) hj4),
      wt_of_pair (Or.inl hM), Nat.add_mul, Nat.one_mul]
    lin []

end LubellMulticolour
