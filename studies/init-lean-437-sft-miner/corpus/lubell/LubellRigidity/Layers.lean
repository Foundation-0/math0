import LubellRigidity.Cost
/-!
# Legal families and their layers

A family with no forbidden triple is a stack of antichains. The induction peels off the top layer.
-/

namespace LubellRigidity

variable {n : Nat}

/-- The forbidden configuration is a strict inclusion `A ⊂ B` with a set `C` incomparable to both.
A legal family avoids it and contains neither the empty nor the full set. -/
def Legal (F : List (Sub n)) : Prop :=
  empty n ∉ F ∧ full n ∉ F ∧
    ¬ ∃ A, A ∈ F ∧ ∃ B, B ∈ F ∧ ∃ C, C ∈ F ∧ Lt A B ∧
      ¬ Le A C ∧ ¬ Le C A ∧ ¬ Le B C ∧ ¬ Le C B

/-- The positive form of the condition on triples. -/
def NoTriple (F : List (Sub n)) : Prop :=
  ∀ A, A ∈ F → ∀ B, B ∈ F → ∀ C, C ∈ F → Lt A B → Comp A C ∨ Comp B C

/-- Duplicate-free legal families, in the form used by the induction. -/
structure Good (F : List (Sub n)) : Prop where
  nodup : F.Nodup
  pos : ∀ X, X ∈ F → 1 ≤ card X
  copos : ∀ X, X ∈ F → 1 ≤ card (compl X)
  tri : NoTriple F

theorem noTriple_of {F : List (Sub n)}
    (h : ¬ ∃ A, A ∈ F ∧ ∃ B, B ∈ F ∧ ∃ C, C ∈ F ∧ Lt A B ∧
      ¬ Le A C ∧ ¬ Le C A ∧ ¬ Le B C ∧ ¬ Le C B) : NoTriple F := by
  intro A hA B hB C hC hAB
  by_cases h₁ : Comp A C
  · exact Or.inl h₁
  · by_cases h₂ : Comp B C
    · exact Or.inr h₂
    · exact absurd ⟨A, hA, B, hB, C, hC, hAB, fun k => h₁ (Or.inl k), fun k => h₁ (Or.inr k),
        fun k => h₂ (Or.inl k), fun k => h₂ (Or.inr k)⟩ h

theorem Legal.noTriple {F : List (Sub n)} (h : Legal F) : NoTriple F := noTriple_of h.2.2

theorem Legal.good {F : List (Sub n)} (h : Legal F) (hF : F.Nodup) : Good F where
  nodup := hF
  pos _ hX := ne_empty_iff.1 fun e => h.1 (e ▸ hX)
  copos _ hX := ne_full_iff.1 fun e => h.2.1 (e ▸ hX)
  tri := h.noTriple

theorem Good.legal {F : List (Sub n)} (h : Good F) : Legal F := by
  refine ⟨fun k => ne_empty_iff.2 (h.pos _ k) rfl, fun k => ne_full_iff.2 (h.copos _ k) rfl, ?_⟩
  rintro ⟨A, hA, B, hB, C, hC, hAB, h₁, h₂, h₃, h₄⟩
  exact (h.tri A hA B hB C hC hAB).elim (fun k => k.elim h₁ h₂) (fun k => k.elim h₃ h₄)

theorem Good.filter {F : List (Sub n)} (h : Good F) (p : Sub n → Bool) : Good (F.filter p) where
  nodup := List.Pairwise.filter _ h.nodup
  pos X hX := h.pos X (List.mem_filter.1 hX).1
  copos X hX := h.copos X (List.mem_filter.1 hX).1
  tri A hA B hB C hC := h.tri A (List.mem_filter.1 hA).1 B (List.mem_filter.1 hB).1 C (List.mem_filter.1 hC).1

/-- The union of a family. -/
def union (F : List (Sub n)) : Sub n := fun i => F.any fun X => X i
/-- The intersection of a family. -/
def inter (F : List (Sub n)) : Sub n := fun i => F.all fun X => X i

theorem le_union {F : List (Sub n)} {X : Sub n} (h : X ∈ F) : Le X (union F) :=
  fun _ hi => List.any_eq_true.2 ⟨X, h, hi⟩

theorem union_le {F : List (Sub n)} {Y : Sub n} (h : ∀ X, X ∈ F → Le X Y) : Le (union F) Y :=
  fun i hi => by
    obtain ⟨X, hX, hXi⟩ := List.any_eq_true.1 hi
    exact h X hX i hXi

theorem inter_le {F : List (Sub n)} {X : Sub n} (h : X ∈ F) : Le (inter F) X :=
  fun _ hi => List.all_eq_true.1 hi X h

theorem le_inter {F : List (Sub n)} {Y : Sub n} (h : ∀ X, X ∈ F → Le Y X) : Le Y (inter F) :=
  fun i hi => List.all_eq_true.2 fun X hX => h X hX i hi

theorem union_nil : union ([] : List (Sub n)) = empty n := rfl

theorem exists_card_max : ∀ {F : List (Sub n)}, F ≠ [] → ∃ X, X ∈ F ∧ ∀ Y, Y ∈ F → card Y ≤ card X
  | [], h => absurd rfl h
  | [X], _ => ⟨X, List.mem_cons_self, fun Y hY => by
      rw [List.mem_singleton.1 hY]; exact Nat.le_refl _⟩
  | X :: Z :: F, _ => by
    obtain ⟨W, hW, h⟩ := exists_card_max (F := Z :: F) (List.cons_ne_nil Z F)
    by_cases hc : card W ≤ card X
    · refine ⟨X, List.mem_cons_self, fun Y hY => ?_⟩
      rcases List.mem_cons.1 hY with rfl | hY
      · exact Nat.le_refl _
      · exact Nat.le_trans (h Y hY) hc
    · refine ⟨W, List.mem_cons_of_mem X hW, fun Y hY => ?_⟩
      rcases List.mem_cons.1 hY with rfl | hY
      · exact Nat.le_of_lt (Nat.lt_of_not_le hc)
      · exact h Y hY

/-- `X` has nothing strictly above it in `F`. -/
def isTop (F : List (Sub n)) (X : Sub n) : Bool := F.all fun Y => !decide (Lt X Y)

theorem isTop_true {F : List (Sub n)} {X : Sub n} (h : isTop F X = true) {Y : Sub n} (hY : Y ∈ F) :
    ¬ Lt X Y := fun k => by
  have := List.all_eq_true.1 h Y hY
  rw [decide_eq_true k] at this
  exact absurd this (by decide)

theorem exists_of_all_false {α : Type} {p : α → Bool} : ∀ {l : List α}, l.all p = false →
    ∃ x, x ∈ l ∧ p x = false
  | [], h => absurd (show true = false from h) (by decide)
  | x :: l, h => by
    cases hx : p x with
    | false => exact ⟨x, List.mem_cons_self, hx⟩
    | true =>
      rw [List.all_cons, hx, Bool.true_and] at h
      obtain ⟨y, hy, hpy⟩ := exists_of_all_false h
      exact ⟨y, List.mem_cons_of_mem x hy, hpy⟩

theorem isTop_false {F : List (Sub n)} {X : Sub n} (h : isTop F X = false) :
    ∃ Y, Y ∈ F ∧ Lt X Y := by
  obtain ⟨Y, hY, hn⟩ := exists_of_all_false h
  refine ⟨Y, hY, ?_⟩
  by_cases k : Lt X Y
  · exact k
  · rw [decide_eq_false k] at hn; exact absurd hn (by decide)

/-- The top layer of `F` and everything else. The set `D` separates them. -/
structure Peel (F T R : List (Sub n)) (D : Sub n) : Prop where
  goodT : Good T
  goodR : Good R
  anti : Anti T
  ne : T ≠ []
  len : R.length < F.length
  mem : ∀ X, X ∈ F ↔ X ∈ T ∨ X ∈ R
  sum : tot wt F = tot wt T + tot wt R
  above : ∀ X, X ∈ T → Lt D X ∧ Lt X (union F)
  below : ∀ X, X ∈ R → Le X D

theorem peel {F : List (Sub n)} (hF : Good F) (hne : F ≠ []) (hU : union F ∉ F) :
    ∃ T R D, Peel F T R D := by
  have hbelow : ∀ X, X ∈ F.filter (fun X => !isTop F X) → ∀ Y, Y ∈ F.filter (isTop F) → Lt X Y := by
    intro X hX Y hY
    obtain ⟨hXF, hX⟩ := List.mem_filter.1 hX
    obtain ⟨hYF, hY⟩ := List.mem_filter.1 hY
    have hXf : isTop F X = false := by
      revert hX; cases isTop F X <;> decide
    obtain ⟨Z, hZ, hXZ⟩ := isTop_false hXf
    have hne : X ≠ Y := fun e => by rw [e, hY] at hXf; exact absurd hXf (by decide)
    rcases hF.tri X hXF Z hZ Y hYF hXZ with (h | h) | (h | h)
    · exact h.lt_of_ne hne
    · exact absurd (h.lt_of_ne hne.symm) (isTop_true hY hXF)
    · exact hXZ.trans_le h
    · by_cases e : Y = Z
      · exact e ▸ hXZ
      · exact absurd (h.lt_of_ne e) (isTop_true hY hZ)
  obtain ⟨X₀, h₀, hmax⟩ := exists_card_max hne
  have h₀T : X₀ ∈ F.filter (isTop F) := by
    refine List.mem_filter.2 ⟨h₀, List.all_eq_true.2 fun Y hY => ?_⟩
    rw [decide_eq_false fun k : Lt X₀ Y => Nat.not_lt.2 (hmax Y hY) k.card_lt]; rfl
  have hmem : ∀ X, X ∈ F ↔ X ∈ F.filter (isTop F) ∨ X ∈ F.filter (fun X => !isTop F X) := by
    intro X
    constructor
    · intro hX
      cases h : isTop F X with
      | true => exact Or.inl (List.mem_filter.2 ⟨hX, h⟩)
      | false => exact Or.inr (List.mem_filter.2 ⟨hX, by rw [h]; rfl⟩)
    · exact fun h => h.elim (fun h => (List.mem_filter.1 h).1) (fun h => (List.mem_filter.1 h).1)
  have hanti : Anti (F.filter (isTop F)) := by
    intro X hX Y hY hle
    by_cases e : X = Y
    · exact e
    · exact absurd (hle.lt_of_ne e) (isTop_true (List.mem_filter.1 hX).2 (List.mem_filter.1 hY).1)
  refine ⟨F.filter (isTop F), F.filter (fun X => !isTop F X), inter (F.filter (isTop F)),
    ⟨hF.filter _, hF.filter _, hanti, List.ne_nil_of_mem h₀T, ?_, hmem, tot_split wt _ F, ?_, ?_⟩⟩
  · refine List.length_filter_lt_length_iff_exists.2 ⟨X₀, h₀, ?_⟩
    rw [(List.mem_filter.1 h₀T).2]; decide
  · intro X hX
    have hXF := (List.mem_filter.1 hX).1
    refine ⟨(inter_le hX).lt_of_ne fun e => hU ?_, (le_union hXF).lt_of_ne fun e => hU (e ▸ hXF)⟩
    have : union F = X := by
      refine (union_le fun Y hY => ?_).antisymm (le_union hXF)
      rcases (hmem Y).1 hY with hY | hY
      · rw [hanti X hX Y hY (e ▸ inter_le hY)]; exact Le.refl Y
      · exact (hbelow Y hY X hX).1
    rw [this]; exact hXF
  · exact fun X hX => le_inter fun Y hY => (hbelow X hX Y hY).1

/-- Taking out the union when it belongs to the family. -/
theorem remove_top {F : List (Sub n)} (hF : Good F) {D : Sub n} (hD : D ∈ F)
    (hle : ∀ X, X ∈ F → Le X D) :
    ∃ G, Good G ∧ G.length < F.length ∧ tot wt F = wt D + tot wt G ∧ D ∉ G ∧
      (∀ X, X ∈ G → Lt X D) ∧ (∀ X, X ∈ F ↔ X = D ∨ X ∈ G) := by
  refine ⟨F.filter fun Y => !decide (Y = D), hF.filter _, ?_, tot_remove wt hF.nodup hD,
    fun h => (mem_remove.1 h).2 rfl,
    fun X hX => (hle X (mem_remove.1 hX).1).lt_of_ne (mem_remove.1 hX).2, fun X => ?_⟩
  · refine List.length_filter_lt_length_iff_exists.2 ⟨D, hD, ?_⟩
    rw [decide_eq_true rfl]; decide
  · rw [mem_remove]
    by_cases e : X = D
    · exact ⟨fun _ => Or.inl e, fun _ => e ▸ hD⟩
    · exact ⟨fun h => Or.inr ⟨h, e⟩, fun h => (h.resolve_left e).1⟩

/-! ## The main induction -/

/-- What the induction knows about a family with union `U`. -/
structure Bound (F : List (Sub n)) : Prop where
  open_top : union F ∉ F → 1 ≤ card (compl (union F)) → tot wt F ≤ card (union F) * unit n
  any_top : 2 ≤ card (compl (union F)) → tot wt F ≤ card (union F) * unit n + excess n
  small : card (union F) ≤ 1 → tot wt F ≤ card (union F) * unit n

/-- A non-empty family whose top layer has several members. -/
theorem open_top_step {F T R : List (Sub n)} {D : Sub n} (p : Peel F T R D) (hR : Bound R)
    (hU : 1 ≤ card (compl (union F))) : tot wt F ≤ card (union F) * unit n := by
  obtain ⟨X₀, h₀⟩ := List.exists_mem_of_ne_nil T p.ne
  have hDX := (p.above X₀ h₀).1
  have hXU := (p.above X₀ h₀).2
  have hDU := card_diff (hDX.1.trans hXU.1)
  rw [p.sum, ← hDU, Nat.add_mul]
  cases hRe : R with
  | nil =>
    show tot wt T + 0 ≤ _
    refine Nat.le_trans ?_ (Nat.le_add_left _ _)
    exact layer_cost p.goodT.nodup p.anti (fun X hX => ⟨(p.above X hX).1.1, (p.above X hX).2.1⟩) p.ne
      fun X hX => cost_one (p.above X hX).1 (p.above X hX).2.1
        (Or.inl (Nat.le_trans hU (Nat.le_add_left _ _)))
  | cons Y R' =>
    have hY : Y ∈ R := by rw [hRe]; exact List.mem_cons_self
    rw [← hRe]
    have hD : 1 ≤ card D := Nat.le_trans (p.goodR.pos Y hY) (card_le (p.below Y hY))
    have hT : tot wt T + excess n ≤ card (diff (union F) D) * unit n :=
      layer_cost p.goodT.nodup p.anti (fun X hX => ⟨(p.above X hX).1.1, (p.above X hX).2.1⟩) p.ne
        fun X hX => cost_two (p.above X hX).1 (p.above X hX).2 hD hU
    have hUR : Le (union R) D := union_le p.below
    have hc : 2 ≤ card (compl (union R)) := by
      have e₁ := card_compl (union R)
      have e₂ := card_compl (union F)
      have h₁ := card_le hUR
      exact Nat.le_of_add_le_add_left (a := card (union R)) (by
        rw [e₁]
        exact Nat.le_trans (by
          have := hDX.card_lt; have := hXU.card_lt
          lin [h₁, hDX.card_lt, hXU.card_lt, hU] :
            card (union R) + 2 ≤ card (union F) + card (compl (union F))) (Nat.le_of_eq e₂))
    have hR' := hR.any_top hc
    have h₂ := Nat.mul_le_mul_right (unit n) (card_le hUR)
    lin [hT, hR', h₂]

theorem bound (hn : 3 ≤ n) : ∀ (k : Nat) (F : List (Sub n)), F.length ≤ k → Good F → Bound F := by
  intro k
  induction k with
  | zero =>
    intro F hk _
    have : F = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hk)
    subst this
    exact ⟨fun _ _ => Nat.zero_le _, fun _ => Nat.zero_le _, fun _ => Nat.zero_le _⟩
  | succ k ih =>
    intro F hk hF
    have hopen : union F ∉ F → 1 ≤ card (compl (union F)) → tot wt F ≤ card (union F) * unit n := by
      intro hU hc
      by_cases hne : F = []
      · rw [hne]; exact Nat.zero_le _
      · obtain ⟨T, R, D, p⟩ := peel hF hne hU
        exact open_top_step p (ih R (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le p.len hk)) p.goodR) hc
    have hcl := card_compl (union F)
    refine ⟨hopen, fun hc => ?_, fun hs => ?_⟩
    · by_cases hU : union F ∈ F
      · obtain ⟨G, hG, hlen, hsum, hDG, hlt, _⟩ := remove_top hF hU fun X hX => le_union hX
        have hb := ih G (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlen hk)) hG
        have hUG : Le (union G) (union F) := union_le fun X hX => (hlt X hX).1
        have hU1 := hF.pos _ hU
        rw [hsum]
        by_cases e : union G = union F
        · have h₁ := hb.open_top (by rw [e]; exact hDG) (by rw [e]; exact Nat.le_of_succ_le hc)
          rw [e] at h₁
          have h2 : 2 ≤ card (union F) := by
            cases hGe : G with
            | nil =>
              rw [hGe, union_nil] at e
              rw [← e, card_empty] at hU1
              exact absurd hU1 (Nat.not_succ_le_zero 0)
            | cons X G' =>
              have hX : X ∈ G := by rw [hGe]; exact List.mem_cons_self
              exact Nat.lt_of_le_of_lt (hG.pos X hX) (hlt X hX).card_lt
          have h₂ := wt_le_excess h2 hc
          lin [h₁, h₂]
        · have hlt' := (hUG.lt_of_ne e).card_lt
          have h₁ := hb.any_top (by
            have := card_compl (union G)
            exact Nat.le_of_add_le_add_left (a := card (union G)) (by
              rw [this]; exact Nat.le_trans (by lin [hlt', hc] :
                card (union G) + 2 ≤ card (union F) + card (compl (union F))) (Nat.le_of_eq hcl)))
          have h₂ := wt_le_unit hU1 (Nat.le_of_succ_le hc)
          have h₃ := Nat.mul_le_mul_right (unit n) hlt'
          rw [Nat.succ_mul] at h₃
          lin [h₁, h₂, h₃]
      · exact Nat.le_trans (hopen hU (Nat.le_of_succ_le hc)) (Nat.le_add_right _ _)
    · have hc : 2 ≤ card (compl (union F)) := by
        refine Nat.le_of_add_le_add_left (a := card (union F)) ?_
        rw [hcl]; exact Nat.le_trans (Nat.add_le_add_right hs 2) hn
      by_cases hU : union F ∈ F
      · obtain ⟨G, hG, _, hsum, _, hlt, _⟩ := remove_top hF hU fun X hX => le_union hX
        cases hGe : G with
        | nil =>
          rw [hsum, hGe]
          show wt (union F) + 0 ≤ _
          refine Nat.le_trans (wt_le_unit (hF.pos _ hU) (Nat.le_of_succ_le hc)) ?_
          have := Nat.mul_le_mul_right (unit n) (hF.pos _ hU)
          rwa [Nat.one_mul] at this
        | cons X G' =>
          have hX : X ∈ G := by rw [hGe]; exact List.mem_cons_self
          have := Nat.lt_of_le_of_lt (hG.pos X hX) (hlt X hX).card_lt
          exact absurd hs (Nat.not_le.2 this)
      · exact hopen hU (Nat.le_of_succ_le hc)

theorem Good.bound {F : List (Sub n)} (hn : 3 ≤ n) (hF : Good F) : Bound F :=
  LubellRigidity.bound hn F.length F (Nat.le_refl _) hF

end LubellRigidity
