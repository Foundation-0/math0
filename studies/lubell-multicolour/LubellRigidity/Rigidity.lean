import LubellRigidity.Layers
/-!
# Rigidity: every legal family heavier than one full layer is explicit
-/

namespace LubellRigidity

variable {n : Nat}

/-- The set `{0, ..., n-1} \ {x}`. -/
def cosingle (x : Fin n) : Sub n := compl (single x)

/-- The family `F_M`: the singletons inside `M`, the set `M`, and the co-singletons containing `M`. -/
def famM (M : Sub n) : List (Sub n) :=
  ((List.finRange n).filter M).map single ++
    M :: ((List.finRange n).filter (compl M)).map cosingle

theorem compl_compl (X : Sub n) : compl (compl X) = X := funext fun i => by
  show (!!X i) = X i; cases X i <;> rfl

theorem compl_le {X Y : Sub n} (h : Le X Y) : Le (compl Y) (compl X) := fun i hi => by
  have h1 : (!Y i) = true := hi
  show (!X i) = true
  cases hx : X i with
  | false => rfl
  | true => rw [h i hx] at h1; exact absurd h1 (by decide)

theorem mem_famM {M X : Sub n} : X ∈ famM M ↔
    X = M ∨ (∃ x, M x = true ∧ X = single x) ∨ (∃ x, M x = false ∧ X = cosingle x) := by
  have hc : ∀ x, compl M x = true ↔ M x = false := fun x => by
    show (!M x) = true ↔ _; cases M x <;> decide
  constructor
  · intro h
    rcases List.mem_append.1 h with h | h
    · obtain ⟨x, hx, e⟩ := List.mem_map.1 h
      exact Or.inr (Or.inl ⟨x, (List.mem_filter.1 hx).2, e.symm⟩)
    · rcases List.mem_cons.1 h with h | h
      · exact Or.inl h
      · obtain ⟨x, hx, e⟩ := List.mem_map.1 h
        exact Or.inr (Or.inr ⟨x, (hc x).1 (List.mem_filter.1 hx).2, e.symm⟩)
  · rintro (rfl | ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · exact List.mem_append.2 (Or.inr List.mem_cons_self)
    · exact List.mem_append.2 (Or.inl (List.mem_map.2 ⟨x, List.mem_filter.2 ⟨List.mem_finRange x, hx⟩, rfl⟩))
    · exact List.mem_append.2 (Or.inr (List.mem_cons_of_mem _
        (List.mem_map.2 ⟨x, List.mem_filter.2 ⟨List.mem_finRange x, (hc x).2 hx⟩, rfl⟩)))

/-! ## Near-extremal layers -/

/-- A bottom layer inside `D`, with at least two elements outside `D`, either contains every
singleton of `D` or loses a whole excess unit. -/
theorem bottom_layer (hn : 3 ≤ n) {G : List (Sub n)} {D : Sub n} (hG : G.Nodup) (hanti : Anti G)
    (hpos : ∀ X, X ∈ G → 1 ≤ card X) (hle : ∀ X, X ∈ G → Le X D) (hD : 2 ≤ card (compl D)) :
    (∀ x, D x = true → single x ∈ G) ∨ tot wt G + excess n ≤ card D * unit n := by
  let S : Sub n := fun x => decide (single x ∈ G)
  have hS : ∀ {x}, S x = true → single x ∈ G := fun h => of_decide_eq_true h
  have hSD : Le S D := fun x hx => hle _ (hS hx) x (single_self x)
  by_cases hall : Le D S
  · exact Or.inl fun x hx => hS (hall x hx)
  refine Or.inr ?_
  have hlt : card S < card D := Lt.card_lt ⟨hSD, hall⟩
  have hsum := card_diff hSD
  rw [tot_split wt (fun X => decide (card X = 1)) G]
  have h1 : tot wt (G.filter fun X => decide (card X = 1)) ≤ card S * unit n := by
    by_cases he : (G.filter fun X => decide (card X = 1)) = []
    · rw [he]; exact Nat.zero_le _
    · have hI : ∀ X, X ∈ G.filter (fun X => decide (card X = 1)) → Le (empty n) X ∧ Le X S := by
        intro X hX
        obtain ⟨hXG, hX1⟩ := List.mem_filter.1 hX
        obtain ⟨x, _, rfl⟩ := eq_single_of_card (of_decide_eq_true hX1)
        exact ⟨empty_le _, single_le (decide_eq_true hXG)⟩
      have h2 := layer_cost (K := 0) (M := card (diff S (empty n)) * unit n)
        (List.Pairwise.filter _ hG)
        (fun X hX Y hY => hanti X (List.mem_filter.1 hX).1 Y (List.mem_filter.1 hY).1) hI he
        fun X hX => cost_one ((empty_le X).lt_of_ne
          (ne_empty_iff.2 (hpos X (List.mem_filter.1 hX).1)).symm) (hI X hX).2 (Or.inr card_empty)
      rwa [diff_empty] at h2
  by_cases he : (G.filter fun X => !decide (card X = 1)) = []
  · rw [he]
    show tot wt _ + 0 + excess n ≤ _
    have h2 := Nat.mul_le_mul_right (unit n) hlt
    rw [Nat.succ_mul] at h2
    lin [h1, h2, excess_le_unit hn]
  · have hI : ∀ X, X ∈ G.filter (fun X => !decide (card X = 1)) →
        2 ≤ card X ∧ Le X (diff D S) := by
      intro X hX
      obtain ⟨hXG, hX1⟩ := List.mem_filter.1 hX
      have hne : card X ≠ 1 := fun e => by rw [decide_eq_true e] at hX1; exact absurd hX1 (by decide)
      refine ⟨Nat.lt_of_le_of_ne (hpos X hXG) hne.symm, fun i hi => mem_diff.2 ⟨hle X hXG i hi, ?_⟩⟩
      cases hSi : S i with
      | false => rfl
      | true =>
        have := hanti _ (hS hSi) X hXG (single_le hi)
        exact absurd (by rw [← this, card_single]) hne
    have h2 := layer_cost (D := empty n) (U := diff D S) (K := excess n)
      (M := card (diff (diff D S) (empty n)) * unit n) (List.Pairwise.filter _ hG)
      (fun X hX Y hY => hanti X (List.mem_filter.1 hX).1 Y (List.mem_filter.1 hY).1)
      (fun X hX => ⟨empty_le X, (hI X hX).2⟩) he
      fun X hX => cost_four (hI X hX).1 (hI X hX).2
        (Nat.le_trans hD (card_le (compl_le (diff_le D S))))
    rw [diff_empty] at h2
    rw [← hsum, Nat.add_mul]
    lin [h1, h2]

/-- The dual statement for a top layer above `D`. -/
theorem top_layer (hn : 3 ≤ n) {T : List (Sub n)} {D : Sub n} (hT : T.Nodup) (hanti : Anti T)
    (hpos : ∀ X, X ∈ T → 1 ≤ card (compl X)) (hle : ∀ X, X ∈ T → Le D X) (hD : 2 ≤ card D) :
    (∀ x, D x = false → cosingle x ∈ T) ∨ tot wt T + excess n ≤ card (compl D) * unit n := by
  have hmem : ∀ X, X ∈ T.map compl ↔ compl X ∈ T := fun X =>
    ⟨fun h => by obtain ⟨Y, hY, e⟩ := List.mem_map.1 h; rw [← e, compl_compl]; exact hY,
     fun h => List.mem_map.2 ⟨_, h, compl_compl X⟩⟩
  have hinj : ∀ {X Y : Sub n}, compl X = compl Y → X = Y := fun {X Y} e => by
    rw [← compl_compl X, e, compl_compl]
  have hnd : (T.map compl).Nodup :=
    List.pairwise_map.2 (List.Pairwise.imp (fun h e => h (hinj e)) hT)
  have key := bottom_layer hn (G := T.map compl) (D := compl D) hnd
    (fun X hX Y hY h => hinj
      (hanti _ ((hmem Y).1 hY) _ ((hmem X).1 hX) (compl_le h)).symm)
    (fun X hX => by have := hpos _ ((hmem X).1 hX); rwa [compl_compl] at this)
    (fun X hX => by have := compl_le (hle _ ((hmem X).1 hX)); rwa [compl_compl] at this)
    (by rw [compl_compl]; exact hD)
  rcases key with h | h
  · exact Or.inl fun x hx => (hmem _).1 (h x (by show (!D x) = true; rw [hx]; rfl))
  · rw [tot_map, tot_congr fun X _ => wt_compl X] at h
    exact Or.inr h

/-- A family strictly inside `D` that covers `D`, with at least two elements outside `D`, is the set
of singletons of `D` or loses a whole excess unit. -/
theorem bottom_family (hn : 3 ≤ n) {G : List (Sub n)} (hG : Good G) (hU : union G ∉ G)
    (hD : 2 ≤ card (compl (union G))) :
    (∀ X, X ∈ G ↔ ∃ x, union G x = true ∧ X = single x) ∨
      tot wt G + excess n ≤ card (union G) * unit n := by
  by_cases hne : G = []
  · subst hne
    refine Or.inl fun X => ⟨fun h => absurd h List.not_mem_nil, ?_⟩
    rintro ⟨x, hx, _⟩
    exact absurd hx Bool.false_ne_true
  obtain ⟨T, R, D, p⟩ := peel hG hne hU
  cases hRe : R with
  | nil =>
    have hmem : ∀ X, X ∈ G ↔ X ∈ T := fun X => by
      rw [p.mem X, hRe]; exact ⟨fun h => h.resolve_right List.not_mem_nil, Or.inl⟩
    have hanti : Anti G := fun X hX Y hY => p.anti X ((hmem X).1 hX) Y ((hmem Y).1 hY)
    refine (bottom_layer hn hG.nodup hanti hG.pos (fun X hX => le_union hX) hD).imp_left fun h X => ?_
    constructor
    · intro hX
      obtain ⟨x, hx⟩ := exists_mem_of_card (hG.pos X hX)
      have hxU := le_union hX x hx
      exact ⟨x, hxU, (hanti _ (h x hxU) X hX (single_le hx)).symm⟩
    · rintro ⟨x, hx, rfl⟩; exact h x hx
  | cons Y R' =>
    refine Or.inr ?_
    have hY : Y ∈ R := by rw [hRe]; exact List.mem_cons_self
    obtain ⟨X₀, h₀⟩ := List.exists_mem_of_ne_nil T p.ne
    have hDX := (p.above X₀ h₀).1
    have hXU := (p.above X₀ h₀).2
    have hDU := card_diff (hDX.1.trans hXU.1)
    have hD1 : 1 ≤ card D := Nat.le_trans (p.goodR.pos Y hY) (card_le (p.below Y hY))
    have hT : tot wt T + (excess n + excess n) ≤ card (diff (union G) D) * unit n :=
      layer_cost p.goodT.nodup p.anti (fun X hX => ⟨(p.above X hX).1.1, (p.above X hX).2.1⟩) p.ne
        fun X hX => cost_three (p.above X hX).1 (p.above X hX).2 hD1 hD
    have hUR : Le (union R) D := union_le p.below
    have hc : 2 ≤ card (compl (union R)) :=
      Nat.le_trans hD (card_le (compl_le (hUR.trans (hDX.1.trans hXU.1))))
    have hR := (p.goodR.bound hn).any_top hc
    have h₂ := Nat.mul_le_mul_right (unit n) (card_le hUR)
    rw [p.sum, ← hDU, Nat.add_mul]
    lin [hT, hR, h₂]

/-! ## The rigidity theorem -/

theorem two_le_compl_of_lt_lt {D X : Sub n} (h : Lt D X) (hX : 1 ≤ card (compl X)) :
    2 ≤ card (compl D) := by
  have e := card_compl D
  have e' := card_compl X
  refine Nat.le_of_add_le_add_left (a := card D) ?_
  rw [e]
  exact Nat.le_trans (by lin [h.card_lt, hX] : card D + 2 ≤ card X + card (compl X)) (Nat.le_of_eq e')

/-- A family that is an antichain weighs at most one full layer. -/
theorem antichain_bound {F : List (Sub n)} (hF : F.Nodup) (hanti : Anti F) : tot wt F ≤ fact n := by
  by_cases hne : F = []
  · rw [hne]; exact Nat.zero_le _
  have h := layer_cost (D := empty n) (U := full n) (K := 0) (M := fact n) hF hanti
    (fun X _ => ⟨empty_le X, le_full X⟩) hne fun X _ => by
      have e1 : diff (full n) (empty n) = full n := diff_empty _
      have e2 : diff (full n) X = compl X := rfl
      unfold loc wt
      rw [e1, e2, diff_empty, card_full, Nat.zero_mul, Nat.add_zero, Nat.mul_comm]
      exact Nat.le_refl _
  exact h

/-- For `n ≤ 2` a family of nonempty proper subsets is an antichain. -/
theorem small_bound {F : List (Sub n)} (hF : Good F) (hn : n ≤ 2) : tot wt F ≤ fact n := by
  refine antichain_bound hF.nodup fun X hX Y hY h => ?_
  by_cases e : X = Y
  · exact e
  · have h1 := two_le_compl_of_lt_lt (h.lt_of_ne e) (hF.copos Y hY)
    have h2 := hF.pos X hX
    have h3 := card_compl X
    exact absurd hn (Nat.not_le.2 (by
      rw [← h3]; exact Nat.add_le_add h2 h1))

/-- **Rigidity.** A legal family of total weight above `n!` is some `F_M` with `2 ≤ |M| ≤ n - 2`. -/
theorem rigidity {F : List (Sub n)} (hF : Good F) (h : fact n < tot wt F) :
    ∃ M : Sub n, 2 ≤ card M ∧ card M + 2 ≤ n ∧ ∀ X, X ∈ F ↔ X ∈ famM M := by
  by_cases hn2 : n ≤ 2
  · exact absurd (small_bound hF hn2) (Nat.not_le.2 h)
  have hn : 3 ≤ n := Nat.lt_of_not_le hn2
  have hn1 : 1 ≤ n := Nat.le_trans (by decide) hn
  have hE := excess_le_unit hn
  rw [fact_eq_unit hn1] at h
  have hcl := card_compl (union F)
  have hb := hF.bound hn
  have hne : F ≠ [] := fun e => by rw [e] at h; exact absurd h (Nat.not_lt_zero _)
  -- the union is not a member
  have hU : union F ∉ F := by
    intro hU
    obtain ⟨G, hG, _, hsum, hDG, hlt, _⟩ := remove_top hF hU fun X hX => le_union hX
    have hw := wt_le_unit (hF.pos _ hU) (hF.copos _ hU)
    have hbG := hG.bound hn
    have hcU := hF.copos _ hU
    have hUn : card (union F) + 1 ≤ n :=
      Nat.le_trans (Nat.add_le_add_left hcU _) (Nat.le_of_eq hcl)
    have hUG : Le (union G) (union F) := union_le fun X hX => (hlt X hX).1
    refine absurd h (Nat.not_lt.2 ?_)
    rw [hsum]
    have h3 := Nat.mul_le_mul_right (unit n) hUn
    rw [Nat.succ_mul] at h3
    by_cases e : union G = union F
    · have h1 := hbG.open_top (by rw [e]; exact hDG) (by rw [e]; exact hcU)
      rw [e] at h1
      lin [h1, hw, h3]
    · have hlt' := hUG.lt_of_ne e
      have h1 := hbG.any_top (two_le_compl_of_lt_lt hlt' hcU)
      have h2 := Nat.mul_le_mul_right (unit n) hlt'.card_lt
      rw [Nat.succ_mul] at h2
      lin [h1, hw, h2, h3, hE]
  -- the union is everything
  have hfull : card (compl (union F)) = 0 := by
    by_cases e : card (compl (union F)) = 0
    · exact e
    · have hc := Nat.pos_of_ne_zero e
      refine absurd h (Nat.not_lt.2 (Nat.le_trans (hb.open_top hU hc) (Nat.mul_le_mul_right _ ?_)))
      exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq hcl)
  have hUn : card (union F) = n := by rw [hfull, Nat.add_zero] at hcl; exact hcl
  obtain ⟨T, R, D, p⟩ := peel hF hne hU
  obtain ⟨X₀, h₀⟩ := List.exists_mem_of_ne_nil T p.ne
  have hDX := (p.above X₀ h₀).1
  have hDc : 2 ≤ card (compl D) := two_le_compl_of_lt_lt hDX (p.goodT.copos X₀ h₀)
  have hDcl := card_compl D
  have hUf : union F = full n := by
    by_cases e : union F = full n
    · exact e
    · have := ne_full_iff.1 e; rw [hfull] at this; exact absurd this (Nat.not_succ_le_zero 0)
  have hdiff : diff (union F) D = compl D := by rw [hUf]; rfl
  -- the top layer costs at most its width
  have hT : tot wt T ≤ card (compl D) * unit n := by
    have := layer_cost (K := 0) p.goodT.nodup p.anti
      (fun X hX => ⟨(p.above X hX).1.1, (p.above X hX).2.1⟩) p.ne
      fun X hX => cost_one (p.above X hX).1 (p.above X hX).2.1 (Or.inl (by
        have h1 := (p.above X hX).2
        have h2 := card_diff h1.1
        lin [Nat.le_of_eq h2.symm, h1.card_lt] : 1 ≤ card (diff (union F) X) + card (compl (union F))))
    rwa [hdiff] at this
  rw [p.sum, show n * unit n = (card D + card (compl D)) * unit n from
    congrArg (· * unit n) hDcl.symm, Nat.add_mul] at h
  have hRbig : card D * unit n < tot wt R := by lin [h, hT]
  have hUR : Le (union R) D := union_le p.below
  have hRb := p.goodR.bound hn
  have hURc : 2 ≤ card (compl (union R)) := Nat.le_trans hDc (card_le (compl_le hUR))
  have hURm : union R ∈ R := by
    by_cases e : union R ∈ R
    · exact e
    · exact absurd hRbig (Nat.not_lt.2 (Nat.le_trans (hRb.open_top e (Nat.le_of_succ_le hURc))
        (Nat.mul_le_mul_right _ (card_le hUR))))
  have hURD : union R = D := by
    by_cases e : union R = D
    · exact e
    · have h2 := Nat.mul_le_mul_right (unit n) (hUR.lt_of_ne e).card_lt
      rw [Nat.succ_mul] at h2
      refine absurd hRbig (Nat.not_lt.2 ?_)
      lin [hRb.any_top hURc, h2, hE]
  rw [hURD] at hURm
  obtain ⟨G, hG, _, hGsum, hDG, hlt, hGmem⟩ := remove_top p.goodR hURm p.below
  have hGb := hG.bound hn
  have hUG : Le (union G) D := union_le fun X hX => (hlt X hX).1
  have hGc : 2 ≤ card (compl (union G)) := Nat.le_trans hDc (card_le (compl_le hUG))
  have hDpos := p.goodR.pos D hURm
  -- the family below `D` is not empty
  have hD2 : 2 ≤ card D := by
    cases hGe : G with
    | nil =>
      refine absurd hRbig (Nat.not_lt.2 ?_)
      rw [hGsum, hGe]
      show wt D + 0 ≤ _
      have := Nat.mul_le_mul_right (unit n) hDpos
      rw [Nat.one_mul] at this
      exact Nat.le_trans (wt_le_unit hDpos (Nat.le_of_succ_le hDc)) this
    | cons X G' =>
      have hX : X ∈ G := by rw [hGe]; exact List.mem_cons_self
      exact Nat.lt_of_le_of_lt (hG.pos X hX) (hlt X hX).card_lt
  have hw := wt_le_excess hD2 hDc
  -- it covers `D`
  have hUGD : union G = D := by
    by_cases e : union G = D
    · exact e
    · have hlt' := (hUG.lt_of_ne e).card_lt
      have h2 := Nat.mul_le_mul_right (unit n) hlt'
      rw [Nat.succ_mul] at h2
      refine absurd hRbig (Nat.not_lt.2 ?_)
      rw [hGsum]
      by_cases hs : card (union G) ≤ 1
      · lin [hGb.small hs, h2, hw, hE]
      · have h3 : 3 ≤ card D := Nat.lt_of_le_of_lt (Nat.lt_of_not_le hs) hlt'
        have h5 : 5 ≤ n := Nat.le_trans (Nat.add_le_add h3 hDc) (Nat.le_of_eq hDcl)
        lin [hGb.any_top hGc, h2, hw, two_excess_le_unit h5]
  have hGU : union G ∉ G := by rw [hUGD]; exact hDG
  have hGle := hGb.open_top hGU (Nat.le_of_succ_le hGc)
  rw [hUGD] at hGle
  rw [hGsum] at h
  -- both outer layers are complete
  have hbot : ∀ X, X ∈ G ↔ ∃ x, D x = true ∧ X = single x := by
    rcases bottom_family hn hG hGU hGc with k | k
    · rwa [hUGD] at k
    · rw [hUGD] at k
      refine absurd h (Nat.not_lt.2 ?_)
      lin [k, hT, hw]
  have htop : ∀ x, D x = false → cosingle x ∈ T := by
    rcases top_layer hn p.goodT.nodup p.anti p.goodT.copos (fun X hX => (p.above X hX).1.1) hD2 with k | k
    · exact k
    · refine absurd h (Nat.not_lt.2 ?_)
      lin [k, hGle, hw]
  refine ⟨D, hD2, Nat.le_trans (Nat.add_le_add_left hDc _) (Nat.le_of_eq hDcl), fun X => ?_⟩
  rw [mem_famM, p.mem X, hGmem X, hbot X]
  constructor
  · rintro (hX | hX | hX)
    · obtain ⟨x, hx⟩ := exists_mem_of_card (p.goodT.copos X hX)
      have hXx : X x = false := by
        have : (!X x) = true := hx
        revert this; cases X x <;> decide
      have hDx : D x = false := by
        cases hd : D x with
        | false => rfl
        | true => rw [(p.above X hX).1.1 x hd] at hXx; exact absurd hXx (by decide)
      refine Or.inr (Or.inr ⟨x, hDx, p.anti X hX _ (htop x hDx) ?_⟩)
      have := compl_le (single_le hx)
      rwa [compl_compl] at this
    · exact Or.inl hX
    · exact Or.inr (Or.inl hX)
  · rintro (hX | hX | ⟨x, hx, rfl⟩)
    · exact Or.inr (Or.inl hX)
    · exact Or.inr (Or.inr hX)
    · exact Or.inl (htop x hx)

end LubellRigidity
