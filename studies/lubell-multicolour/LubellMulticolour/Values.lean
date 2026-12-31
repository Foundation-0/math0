import LubellMulticolour.Exact
/-!
# The exact maximum for every number of colours

`k = 1` is the sharp bound for one legal family, `2 ≤ k ≤ n - 3` is `multicolour_upper` with
`multicolour_attained`, `k = n - 2` is settled here, and for `k ≥ n - 1` the whole lattice without its
two ends splits.
-/

namespace LubellMulticolour

open LubellRigidity LubellRigidity.Frac

variable {n k : Nat}

/-! ## Seven points -/

/-- A light class with no pair and no co-pair loses something when `n = 7`. -/
theorem mid_strict {G : List (Sub 7)} (hG : Good G) (h3 : ∀ X, X ∈ G → 3 ≤ card X ∧ card X ≤ 4)
    {P Q : Sub 7} (hP : card P = 3) (hQ : card Q = 4) (oP : P ∉ G) (oQ : Q ∉ G) :
    tot wt G < fact 7 := by
  by_cases ha : Anti G
  · by_cases e : ∃ X, X ∈ G ∧ card X = 3
    · obtain ⟨X, hX, hc⟩ := e
      exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (wt_pos X))
        (anti_gap hG.nodup ha (fun Y hY => by rw [hc]; exact (h3 Y hY).1) hX oP (hP.trans hc.symm))
    · cases hGe : G with
      | nil => exact fact_pos 7
      | cons X G' =>
        have hX : X ∈ G := by rw [hGe]; exact List.mem_cons_self
        have hc : card X = 4 := Nat.le_antisymm (h3 X hX).2
          (Nat.lt_of_le_of_ne (h3 X hX).1 fun k => e ⟨X, hX, k.symm⟩)
        rw [← hGe]
        exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (wt_pos X))
          (anti_gap_dual hG.nodup ha (fun Y hY => by rw [hc]; exact (h3 Y hY).2) hX oQ
            (hQ.trans hc.symm))
  · refine Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (excess_pos 7))
      (stack_gap (by decide) hG (fun X hX => Nat.le_of_succ_le (h3 X hX).1) (fun X hX => ?_) ha)
    refine Nat.le_of_add_le_add_left (a := card X) ?_
    rw [card_compl]
    exact Nat.le_trans (Nat.add_le_add_right (h3 X hX).2 2) (by decide)

/-- On seven points some light class has weight below one. -/
theorem seven_strict {c : Sub 7 → Fin 5} {F : List (Sub 7)} (hF : F.Nodup) (hc : LegalColouring c F)
    {a b : Fin 5} {M : Sub 7} (t : Two c F a b M) (hM : card M = 3 ∨ card M = 4) :
    ∃ i, i ≠ a ∧ i ≠ b ∧ tot wt (cls c F i) < fact 7 := by
  have e := card_compl M
  obtain ⟨P, Q, hP, hQ, oP, oQ⟩ : ∃ P Q : Sub 7, card P = 3 ∧ card Q = 4 ∧
      (∀ i, i ≠ a → i ≠ b → P ∉ cls c F i) ∧ ∀ i, i ≠ a → i ≠ b → Q ∉ cls c F i := by
    rcases hM with h | h
    · exact ⟨M, compl M, h, by rw [h] at e; exact Nat.add_left_cancel (n := 3) e,
        fun i h1 h2 => (t.out i h1 h2).1, fun i h1 h2 => (t.out i h1 h2).2⟩
    · exact ⟨compl M, M, by rw [h] at e; exact Nat.add_left_cancel (n := 4) e, h,
        fun i h1 h2 => (t.out i h1 h2).2, fun i h1 h2 => (t.out i h1 h2).1⟩
  let u : Sub 7 := initial 7 2
  let v : Sub 7 := initial 7 5
  have hu : card u = 2 := card_initial 2 (by decide)
  have hv : card v = 5 := card_initial 5 (by decide)
  by_cases hex : ∃ i, i ≠ a ∧ i ≠ b ∧ i ≠ c u ∧ i ≠ c v
  · obtain ⟨i, ia, ib, iu, iv⟩ := hex
    refine ⟨i, ia, ib, ?_⟩
    have hG := hc.good hF i
    have hl := t.low i ia ib
    have ou : u ∉ cls c F i := fun h => iu (mem_cls.1 h).2
    have ov : v ∉ cls c F i := fun h => iv (mem_cls.1 h).2
    have gap : ∀ X, X ∈ cls c F i → ∀ Z, Z ∉ cls c F i →
        ((card X = 2 ∧ card Z = 2) ∨ (card X + 2 = 7 ∧ card Z + 2 = 7)) →
        tot wt (cls c F i) < fact 7 := fun X hX Z hZ h =>
      Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (excess_pos 7))
        (pair_gap (by decide) hG (fun Y hY => (hl Y hY).1) (fun Y hY => (hl Y hY).2) hX hZ h)
    by_cases e2 : ∃ X, X ∈ cls c F i ∧ card X = 2
    · obtain ⟨X, hX, h⟩ := e2
      exact gap X hX u ou (Or.inl ⟨h, hu⟩)
    by_cases e5 : ∃ X, X ∈ cls c F i ∧ card X = 5
    · obtain ⟨X, hX, h⟩ := e5
      exact gap X hX v ov (Or.inr ⟨by rw [h], by rw [hv]⟩)
    refine mid_strict hG (fun X hX => ⟨?_, ?_⟩) hP hQ (oP i ia ib) (oQ i ia ib)
    · exact Nat.lt_of_le_of_ne (hl X hX).1 fun k => e2 ⟨X, hX, k.symm⟩
    · have h5 : card X ≤ 5 := Nat.le_of_add_le_add_right (b := 2) (of_cotwo (hl X hX).2)
      exact Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h5 fun k => e5 ⟨X, hX, k⟩)
  · exfalso
    -- four colours cannot be all five
    have count : ∀ r : Fin 5, tot (fun i => (decide (i = r)).toNat * 1) (List.finRange 5) = 1 :=
      fun r => tot_point (fun _ => 1) r (List.nodup_finRange 5) (List.mem_finRange r)
    have h1 : tot (fun _ : Fin 5 => 1) (List.finRange 5) ≤
        tot (fun i => ((decide (i = a)).toNat * 1 + (decide (i = b)).toNat * 1) +
          ((decide (i = c u)).toNat * 1 + (decide (i = c v)).toNat * 1)) (List.finRange 5) := by
      refine tot_le fun i _ => ?_
      by_cases ia : i = a
      · rw [decide_eq_true ia]
        exact Nat.le_trans (Nat.le_add_right 1 _) (Nat.le_add_right _ _)
      by_cases ib : i = b
      · rw [decide_eq_true ib]
        exact Nat.le_trans (Nat.le_add_left 1 _) (Nat.le_add_right _ _)
      by_cases iu : i = c u
      · rw [decide_eq_true iu]
        exact Nat.le_trans (Nat.le_add_right 1 _) (Nat.le_add_left _ _)
      by_cases iv : i = c v
      · rw [decide_eq_true iv]
        exact Nat.le_trans (Nat.le_add_left 1 _) (Nat.le_add_left _ _)
      exact absurd ⟨i, ia, ib, iu, iv⟩ hex
    rw [tot_add, tot_add, tot_add, count, count, count, count, tot_const, List.length_finRange] at h1
    exact absurd h1 (by decide)

/-- On seven points every weight is a multiple of `48` out of `5040`. -/
theorem wt_seven {X : Sub 7} (h1 : 1 ≤ card X) (h2 : 1 ≤ card (compl X)) : ∃ m, wt X = 48 * m := by
  have h3 : card X ≤ 6 := Nat.le_of_succ_le_succ (of_cotwo h2)
  rw [wt_eq]
  generalize card X = d at h1 h3 ⊢
  match d, h1, h3 with
  | 0, h, _ => exact absurd h (by decide)
  | d + 7, _, h => exact absurd (Nat.le_trans (Nat.le_add_left 7 d) h) (by decide)
  | 1, _, _ => exact ⟨15, rfl⟩
  | 2, _, _ => exact ⟨5, rfl⟩
  | 3, _, _ => exact ⟨3, rfl⟩
  | 4, _, _ => exact ⟨3, rfl⟩
  | 5, _, _ => exact ⟨5, rfl⟩
  | 6, _, _ => exact ⟨15, rfl⟩

theorem tot_seven : ∀ {F : List (Sub 7)}, (∀ X, X ∈ F → 1 ≤ card X ∧ 1 ≤ card (compl X)) →
    ∃ m, tot wt F = 48 * m
  | [], _ => ⟨0, rfl⟩
  | X :: F, h => by
    obtain ⟨p, hp⟩ := wt_seven (h X List.mem_cons_self).1 (h X List.mem_cons_self).2
    obtain ⟨q, hq⟩ := tot_seven (F := F) fun Y hY => h Y (List.mem_cons_of_mem X hY)
    exact ⟨p + q, by show wt X + tot wt F = _; rw [hp, hq, Nat.mul_add]⟩

/-! ## `k = n - 2` -/

theorem triple_small (hn : 8 ≤ n) : 2 * (fact 3 * fact (n - 3)) ≤ excess n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, (Nat.sub_add_cancel hn).symm⟩
  show 2 * (6 * fact (m + 5)) ≤ 2 * ((m + 6) * fact (m + 5))
  exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ (Nat.le_add_left 6 m))

theorem near_tot (hn : 5 ≤ n) (h6 : n ≠ 6) (hk : k + 2 = n) {c : Sub n → Fin k} {F : List (Sub n)}
    (hF : F.Nodup) (hc : LegalColouring c F) : tot wt F ≤ k * fact n + excess n := by
  rcases two_or (Nat.le_of_succ_le hn) hF hc with h | ⟨a, b, M, t⟩
  · exact h
  rcases wt_pair_or t.two t.cotwo with hM | ⟨h3, h3'⟩
  · exact t.pair_case (m := n - 5) (Nat.sub_add_cancel hn) hk hF hc hM
  by_cases h8 : 8 ≤ n
  · exact Nat.le_trans t.upper (Nat.add_le_add_left
      (Nat.le_trans (Nat.mul_le_mul_left 2 (wt_le_triple h3 h3')) (triple_small h8)) _)
  · have h7 : n = 7 := by
      have h1 : 6 ≤ n := Nat.le_trans (Nat.add_le_add_right h3 3) h3'
      exact Nat.le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_not_le h8))
        (Nat.lt_of_le_of_ne h1 (Ne.symm h6))
    subst h7
    have hk5 : k = 5 := Nat.add_right_cancel (m := 2) hk
    subst hk5
    have hM : card M = 3 ∨ card M = 4 := by
      by_cases e : card M = 3
      · exact Or.inl e
      · exact Or.inr (Nat.le_antisymm (Nat.le_of_add_le_add_right (b := 3) h3')
          (Nat.lt_of_le_of_ne h3 (Ne.symm e)))
    have hw : wt M = 144 := by rcases hM with e | e <;> rw [wt_eq, e] <;> rfl
    obtain ⟨i, ia, ib, hi⟩ := seven_strict hF hc t hM
    have h1 := t.upper_loss ia ib (s := 1) hi
    obtain ⟨m, hm⟩ := tot_seven (F := F) fun X hX =>
      have hX : X ∈ cls c F (c X) := mem_cls.2 ⟨hX, rfl⟩
      ⟨(hc.good hF _).pos X hX, (hc.good hF _).copos X hX⟩
    rw [hm, hw] at h1
    rw [hm]
    have h2 : 48 * m < 48 * 531 := Nat.lt_of_lt_of_le h1 (by decide)
    have h3 : m ≤ 530 := Nat.le_of_not_lt fun h =>
      Nat.not_le.2 h2 (Nat.mul_le_mul_left 48 (h : 531 ≤ m))
    exact Nat.le_trans (Nat.mul_le_mul_left 48 h3) (by decide)

/-- **`k = n - 2` colours.** For `n ≥ 5` and `n ≠ 6` the maximum is `k + 1 / C(n, 2)`. -/
theorem near_value (hn : 5 ≤ n) (h6 : n ≠ 6) (hk : k + 2 = n) :
    (∃ F : List (Sub n), F.Nodup ∧ Splits k F ∧ lubell F ≈ bound n k 1) ∧
    ∀ F : List (Sub n), F.Nodup → Splits k F → lubell F ≤ bound n k 1 := by
  refine ⟨next_attained (Nat.le_of_succ_le hn) hk, fun F hF ⟨c, hc⟩ => ?_⟩
  rw [rep_le (fact_pos n) (lubell_rep F) (rep_bound (Nat.le_trans (by decide) hn) k 1), Nat.one_mul]
  exact near_tot hn h6 hk hF hc

/-- **`2 ≤ k ≤ n - 3` colours, and `k = 2`, `n = 4`.** The maximum is `k + 2 / C(n, 2)`. -/
theorem main_value (hn : 4 ≤ n) (h2k : 2 ≤ k) (hk : k = 2 ∨ k + 3 ≤ n) :
    (∃ F : List (Sub n), F.Nodup ∧ Splits k F ∧ lubell F ≈ bound n k 2) ∧
    ∀ F : List (Sub n), F.Nodup → Splits k F → lubell F ≤ bound n k 2 :=
  ⟨multicolour_attained hn h2k hk, fun _ hF h => multicolour_upper hn hF h⟩

/-! ## Six points and four colours -/

theorem six_tot {c : Sub 6 → Fin 4} {F : List (Sub 6)} (hF : F.Nodup) (hc : LegalColouring c F) :
    tot wt F ≤ 4 * fact 6 + 2 * 36 := by
  rcases two_or (by decide) hF hc with h | ⟨a, b, M, t⟩
  · exact Nat.le_trans h (by decide)
  rcases wt_pair_or t.two t.cotwo with hM | ⟨h3, h3'⟩
  · exact Nat.le_trans (t.pair_case (m := 1) rfl rfl hF hc hM) (by decide)
  · exact Nat.le_trans t.upper (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (wt_le_triple h3 h3')) _)

/-- A triple and its complement, with their heavy classes, and the layers of size two and four. -/
def sixFam : List (Sub 6) :=
  famM (initial 6 3) ++ (famM (compl (initial 6 3)) ++ (layer 6 2 ++ layer 6 4))

def sixTone (X : Sub 6) : Fin 4 :=
  if card X = 2 then 2 else if card X = 4 then 3
  else if (famM (initial 6 3)).any (fun Y => decide (X = Y)) = true then 0 else 1

theorem six_attained : sixFam.Nodup ∧ LegalColouring sixTone sixFam ∧
    tot wt sixFam = 4 * fact 6 + 2 * 36 := by
  have hM : card (initial 6 3) = 3 := card_initial 3 (by decide)
  have hN : card (compl (initial 6 3)) = 3 := by
    have := card_compl (initial 6 3)
    rw [hM] at this; exact Nat.add_left_cancel (n := 3) this
  have g1 := famM_good (M := initial 6 3) (by rw [hM]; decide) (by rw [hM]; decide)
  have g2 := famM_good (M := compl (initial 6 3)) (by rw [hN]; decide) (by rw [hN]; decide)
  have sizes : ∀ {N X : Sub 6}, card N = 3 → X ∈ famM N → card X ≠ 2 ∧ card X ≠ 4 := by
    intro N X hN hX
    by_cases e : X = N
    · rw [e, hN]; decide
    · rcases card_sides (mem_remove.2 ⟨hX, e⟩) with h | h
      · rw [h]; decide
      · rw [show card X = 5 from Nat.succ.inj h]; decide
  have hmem : ∀ {X}, X ∈ sixFam → X ∈ famM (initial 6 3) ∨ X ∈ famM (compl (initial 6 3)) ∨
      card X = 2 ∨ card X = 4 := fun hX => by
    rcases List.mem_append.1 hX with h | h
    · exact Or.inl h
    · rcases List.mem_append.1 h with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ((List.mem_append.1 h).imp mem_layer.1 mem_layer.1))
  refine ⟨?_, fun i => ?_, ?_⟩
  · refine List.nodup_append.2 ⟨g1.nodup, List.nodup_append.2 ⟨g2.nodup, List.nodup_append.2
      ⟨nodup_layer 2, nodup_layer 4, fun X hX Y hY e => ?_⟩, fun X hX Y hY e => ?_⟩, fun X hX Y hY e => ?_⟩
    · have h1 := mem_layer.1 hX
      rw [e, mem_layer.1 hY] at h1; exact absurd h1 (by decide)
    · have h1 := sizes hN hX
      rw [e] at h1
      exact (List.mem_append.1 hY).elim (fun h => h1.1 (mem_layer.1 h)) fun h => h1.2 (mem_layer.1 h)
    · rcases List.mem_append.1 hY with h | h
      · exact famM_disjoint (by rw [hM]; decide) (by rw [hM]; decide) hX (e ▸ h)
      · have h1 := sizes hM hX
        rw [e] at h1
        exact (List.mem_append.1 h).elim (fun h => h1.1 (mem_layer.1 h)) fun h => h1.2 (mem_layer.1 h)
  · have get : ∀ X, X ∈ cls sixTone sixFam i → (card X = 2 ∧ i = 2) ∨ (card X = 4 ∧ i = 3) ∨
        (X ∈ famM (initial 6 3) ∧ i = 0) ∨ (X ∈ famM (compl (initial 6 3)) ∧ i = 1) := by
      intro X hX
      obtain ⟨hX, hi⟩ := mem_cls.1 hX
      unfold sixTone at hi
      split at hi
      · next h => exact Or.inl ⟨h, hi⟩
      · next h2 =>
        split at hi
        · next h => exact Or.inr (Or.inl ⟨h, hi⟩)
        · next h4 =>
          split at hi
          · next h => exact Or.inr (Or.inr (Or.inl ⟨any_famM.1 h, hi⟩))
          · next h =>
            refine Or.inr (Or.inr (Or.inr ⟨?_, hi⟩))
            exact ((hmem hX).resolve_left fun k => h (any_famM.2 k)).resolve_right
              fun k => k.elim h2 h4
    match i, get with
    | ⟨0, _⟩, get =>
      exact legal_mono g1.legal fun X hX => by
        rcases get X hX with ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, h⟩
        · exact absurd h (by decide +revert)
        · exact absurd h (by decide +revert)
        · exact h
        · exact absurd h (by decide +revert)
    | ⟨1, _⟩, get =>
      exact legal_mono g2.legal fun X hX => by
        rcases get X hX with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩
        · exact absurd h (by decide +revert)
        · exact absurd h (by decide +revert)
        · exact absurd h (by decide +revert)
        · exact h
    | ⟨2, _⟩, get =>
      exact legal_of_card (m := 2) (by decide) (by decide) fun X hX => by
        rcases get X hX with ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
        · exact h
        · exact absurd h (by decide +revert)
        · exact absurd h (by decide +revert)
        · exact absurd h (by decide +revert)
    | ⟨3, _⟩, get =>
      exact legal_of_card (m := 4) (by decide) (by decide) fun X hX => by
        rcases get X hX with ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩
        · exact absurd h (by decide +revert)
        · exact h
        · exact absurd h (by decide +revert)
        · exact absurd h (by decide +revert)
  · unfold sixFam
    rw [tot_append, tot_append, tot_append, tot_famM (by rw [hM]; decide), tot_famM (by rw [hN]; decide),
      tot_layer (by decide), tot_layer (by decide), wt_eq, wt_eq, hM, hN]
    rfl

/-- **Six points, four colours.** The maximum is `4 + 2 / C(6, 3) = 4 + 1 / 10`. -/
theorem six_value :
    (∃ F : List (Sub 6), F.Nodup ∧ Splits 4 F ∧ lubell F ≈ (4 + ⟨2, choose 6 3⟩ : Frac)) ∧
    ∀ F : List (Sub 6), F.Nodup → Splits 4 F → lubell F ≤ (4 + ⟨2, choose 6 3⟩ : Frac) := by
  have hr : Rep (fact 6) (4 + ⟨2, choose 6 3⟩ : Frac) (4 * fact 6 + 2 * 36) :=
    (rep_nat _ 4).add ⟨by decide, by decide⟩
  obtain ⟨h1, h2, h3⟩ := six_attained
  exact ⟨⟨sixFam, h1, ⟨sixTone, h2⟩, (rep_equiv (fact_pos 6) (lubell_rep _) hr).2 h3⟩,
    fun F hF ⟨c, hc⟩ => (rep_le (fact_pos 6) (lubell_rep F) hr).2 (six_tot hF hc)⟩

/-! ## `k ≥ n - 1` -/

/-- **`k ≥ n - 1` colours.** All nonempty proper subsets split, with total weight `n - 1`; no family
that splits is heavier. -/
theorem full_value (hn : 2 ≤ n) (hk : n ≤ k + 1) :
    (∃ F : List (Sub n), F.Nodup ∧ Splits k F ∧ lubell F ≈ OfNat.ofNat (n - 1)) ∧
    ∀ F : List (Sub n), F.Nodup → Splits k F → lubell F ≤ OfNat.ofNat (n - 1) := by
  have htot : tot wt (properSubs n) = (n - 1) * fact n := by
    have h := tot_properSubs (Nat.le_of_succ_le hn)
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, (Nat.sub_add_cancel hn).symm⟩
    refine Nat.add_left_cancel (n := fact (m + 2)) (Nat.add_left_cancel (n := fact (m + 2)) ?_)
    rw [h, fact_succ (m + 2)]
    show (m + 1 + 1 + 1) * _ = _ + (_ + (m + 1) * _)
    rw [Nat.add_mul (m + 1 + 1), Nat.add_mul (m + 1) 1]
    lin []
  have hr := rep_nat (fact n) (n - 1)
  have h1k : 1 ≤ k := Nat.le_of_succ_le_succ (Nat.le_trans hn hk)
  refine ⟨⟨properSubs n, nodup_properSubs, ?_, (rep_equiv (fact_pos n) (lubell_rep _) hr).2 htot⟩,
    fun F hF ⟨c, hc⟩ => (rep_le (fact_pos n) (lubell_rep F) hr).2 ?_⟩
  · obtain ⟨c, hc⟩ := ramsey_lower h1k hk
    refine ⟨c, fun i => ⟨fun h => (mem_properSubs.1 (mem_cls.1 h).1).1 rfl,
      fun h => (mem_properSubs.1 (mem_cls.1 h).1).2 rfl, ?_⟩⟩
    rintro ⟨A, hA, B, hB, C, hC, h⟩
    have eA := (mem_cls.1 hA).2
    have eB := (mem_cls.1 hB).2
    have eC := (mem_cls.1 hC).2
    exact hc ⟨A, B, C, eA.symm.trans eB, eC.symm.trans eB, h⟩
  · rw [← htot]
    refine tot_le_of_subset hF nodup_properSubs fun X hX => mem_properSubs.2 ?_
    have hX : X ∈ cls c F (c X) := mem_cls.2 ⟨hX, rfl⟩
    exact ⟨fun e => (hc (c X)).1 (e ▸ hX), fun e => (hc (c X)).2.1 (e ▸ hX)⟩

end LubellMulticolour
