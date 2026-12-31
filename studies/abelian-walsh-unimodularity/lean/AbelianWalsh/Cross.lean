import AbelianWalsh.Quarter

/-
The shape of `S ∩ (S + d)` for `d` outside `J`, and of the complement for `d` in `J`, in terms of the three
subsets of `J` cut out by the other cosets.
-/

namespace AbelianWalsh

section
variable {k : Nat} {S J A B X Y Z : Subset k} {a b c : V k}

/-- Two subspaces with sum `J`. -/
structure Axes (J A B : Subset k) : Prop where
  sa : IsSub A
  sb : IsSub B
  la : ∀ y, A y = true → J y = true
  lb : ∀ y, B y = true → J y = true
  span : ∀ y, J y = true → ∃ p q, A p = true ∧ B q = true ∧ y = p + q

theorem Axes.symm (h : Axes J A B) : Axes J B A :=
  ⟨h.sb, h.sa, h.lb, h.la, fun y hy => by
    obtain ⟨p, q, hp, hq, e⟩ := h.span y hy
    exact ⟨q, p, hq, hp, by rw [e, AbelianWalsh.add_comm]⟩⟩

/-- `X` lies in an affine hyperplane of `J`. -/
def Half (J X : Subset k) : Prop :=
  ∃ m v e, Lin m ∧ J v = true ∧ m v = true ∧ ∀ y, X y = true → m y = e

/-- `X` is a cross and `Y ∩ (Z + j)` a coset of its second axis. -/
def Bar (J X Y Z : Subset k) (j : V k) : Prop :=
  ∃ A B u q, Axes J A B ∧ 2 * card A ≤ card J ∧ 4 * card B ≤ card J ∧ J u = true ∧ J q = true ∧
    (∀ y, X y = true ↔ (A (y + u) = true ∨ B (y + u) = true)) ∧
    ∀ y, (Y y = true ∧ Z (y + j) = true) ↔ B (y + q) = true

/-- `X` and `Y ∩ (Z + j)` are translates of one cross. -/
def Twin (J X Y Z : Subset k) (j : V k) : Prop :=
  ∃ A B u q, Axes J A B ∧ 4 * card A ≤ card J ∧ 4 * card B ≤ card J ∧ J u = true ∧ J q = true ∧
    (∀ y, X y = true ↔ (A (y + u) = true ∨ B (y + u) = true)) ∧
    ∀ y, (Y y = true ∧ Z (y + j) = true) ↔ (A (y + q) = true ∨ B (y + q) = true)

theorem and_iff_mk {p q : Bool} : (p && q) = true ↔ (p = true ∧ q = true) := by rw [Bool.and_eq_true]

theorem Quarter.d_ne (h : Quarter S J a b c) {j : V k} (hj : J j = true) : J (a + j) = false := by
  rw [h.sJ.add_right hj, h.ha]

/-- **Directions outside `J`.** -/
theorem Quarter.cross (h : Quarter S J a b c) (h0 : ∃ y, piece S J a y = true) {j : V k}
    (hj : J j = true) (hq : ∃ y, piece S J b y = true ∧ piece S J c (y + j) = true) :
    Half J (piece S J a) ∨ Bar J (piece S J a) (piece S J b) (piece S J c) j ∨
      Twin J (piece S J a) (piece S J b) (piece S J c) j := by
  have hdJ := h.d_ne hj
  have hd : a + j ≠ 0 := by intro e; rw [e, h.sJ.zero] at hdJ; exact Bool.noConfusion hdJ
  -- translation of the pairs
  have E0 : ∀ y, piece S J a y = true ↔
      (J y = true ∧ S (y + j) = true ∧ S (y + j + (a + j)) = true) := by
    intro y
    rw [piece_iff, show y + j + (a + j) = y + a by simp only [ac]]
    exact ⟨fun h1 => ⟨h1.1, h.full _ (h.sJ.add _ _ h1.1 hj), h1.2⟩, fun h1 => ⟨h1.1, h1.2.2⟩⟩
  have E2 : ∀ z, (piece S J b z = true ∧ piece S J c (z + j) = true) ↔
      (J z = true ∧ S (z + b) = true ∧ S (z + b + (a + j)) = true) := by
    intro z
    rw [piece_iff, piece_iff, show z + b + (a + j) = z + j + c by rw [← h.sum]; simp only [ac]]
    exact ⟨fun h1 => ⟨h1.1.1, h1.1.2, h1.2.2⟩, fun h1 => ⟨⟨h1.1, h1.2.1⟩, h.sJ.add _ _ h1.1 hj, h1.2.2⟩⟩
  obtain ⟨x0, hx0⟩ := h0
  obtain ⟨y0, hy0⟩ := hq
  rcases h.core.inter _ hd with ⟨l, v, e, hl, hv, hld, h1⟩ | ⟨x, A, B, hAB, hA, hB, h1⟩
  · refine Or.inl ?_
    by_cases h2 : ∃ v', J v' = true ∧ l v' = true
    · obtain ⟨v', h3, h4⟩ := h2
      refine ⟨l, v', e ^^ l j, hl, h3, h4, fun y hy => ?_⟩
      have := h1 _ ((E0 y).1 hy).2.1 ((E0 y).1 hy).2.2
      rw [hl] at this; rw [← this]; cases l y <;> cases l j <;> rfl
    · exfalso
      have lJ : ∀ y, J y = true → l y = false := fun y hy => by
        cases h3 : l y
        · rfl
        · exact (h2 ⟨y, hy, h3⟩).elim
      have la : l a = false := by rw [hl, lJ j hj, Bool.xor_false] at hld; exact hld
      have e1 := h1 _ ((E0 x0).1 hx0).2.1 ((E0 x0).1 hx0).2.2
      rw [hl, lJ _ ((E0 x0).1 hx0).1, lJ j hj] at e1
      have e2 := h1 _ ((E2 y0).1 hy0).2.1 ((E2 y0).1 hy0).2.2
      rw [hl, lJ _ ((E2 y0).1 hy0).1, ← e1] at e2
      have lb : l b = false := by rw [← Bool.false_xor (l b)]; exact e2
      have lc : l c = false := by rw [← h.sum, hl, la, lb]; rfl
      have key : ∀ {a}, J (v + a) = true → l a = false → False := fun {a} h2 h3 => by
        have := lJ _ h2; rw [hl, hv, h3] at this; exact Bool.noConfusion this
      rcases h.cosets v with h2 | h2 | h2 | h2
      · rw [lJ v h2] at hv; exact Bool.noConfusion hv
      · exact key h2 la
      · exact key h2 lb
      · exact key h2 lc
  -- cosets modulo the direction `a + j`
  have cos : ∀ y, (J y = true ∨ J (y + (a + j)) = true) ∨ (J (y + b) = true ∨ J (y + (a + j) + b) = true) := by
    intro y
    rcases h.cosets y with h2 | h2 | h2 | h2
    · exact Or.inl (Or.inl h2)
    · exact Or.inl (Or.inr (by rw [← AbelianWalsh.add_assoc, h.sJ.add_right hj]; exact h2))
    · exact Or.inr (Or.inl h2)
    · refine Or.inr (Or.inr ?_)
      rw [show y + (a + j) + b = y + (a + b) + j by simp only [ac], h.sJ.add_right hj, h.sum]; exact h2
  have hbd : J (a + j + b) = false := by
    rw [show a + j + b = a + b + j by simp only [ac], h.sJ.add_right hj, h.sum, h.hc]
  -- the claim with the centre in `J` or `J + b`
  have main : ∀ {A B : Subset k} {x : V k}, VP A B → A (a + j) = true → B (a + j) = true →
      (∀ y, (A (y + x) = true ∨ B (y + x) = true) ↔ (S y = true ∧ S (y + (a + j)) = true)) →
      (J x = true ∨ J (x + b) = true) → (∃ β, B β = true ∧ J (β + b) = true) →
      Half J (piece S J a) ∨ Bar J (piece S J a) (piece S J b) (piece S J c) j ∨
        Twin J (piece S J a) (piece S J b) (piece S J c) j := by
    clear h1 hA hB hAB
    intro A B x hAB hA hB h1 hx ⟨β, hβ, hβJ⟩
    have sA := hAB.sa.inter h.sJ
    have sB := hAB.sb.inter h.sJ
    have szd : ∀ {A : Subset k}, IsSub A → A (a + j) = true → 4 * card A ≤ 2 ^ k →
        2 * card (fun y => A y && J y) ≤ card J := by
      intro A hA hAd cA
      have h2 := (hA.inter h.sJ).card_adj (v := a + j) (by show (A (a + j) && J (a + j)) = false; rw [hdJ, Bool.and_false])
      have h3 : card (adjoin (fun y => A y && J y) (a + j)) ≤ card A := card_mono (fun y hy => by
        rcases adj_cases hy with h4 | h4
        · exact (and_iff_mk.1 h4).1
        · have := (and_iff_mk.1 h4).1; rwa [hA.add_right hAd] at this)
      have := h.cJ; omega
    have sz4 : ∀ {A : Subset k}, IsSub A → A (a + j) = true → 4 * card A ≤ 2 ^ k →
        (∃ α, A α = true ∧ J (α + b) = true) → 4 * card (fun y => A y && J y) ≤ card J := by
      intro A hA hAd cA ⟨α, hα, hαJ⟩
      have hαJ' : J α = false := by
        cases h4 : J α
        · rfl
        · rw [h.sJ.add_left h4, h.hb] at hαJ; exact Bool.noConfusion hαJ
      have hαd : J (α + (a + j)) = false := by
        rw [← h.sJ.add_right hαJ, show α + (a + j) + (α + b) = a + j + b by simp only [ac], hbd]
      have h2 := (hA.inter h.sJ).card_adj (v := a + j)
        (by show (A (a + j) && J (a + j)) = false; rw [hdJ, Bool.and_false])
      have h3 := ((hA.inter h.sJ).adj (a + j)).card_adj (v := α) (by
        show ((A α && J α) || (A (α + (a + j)) && J (α + (a + j)))) = false
        rw [hαJ', hαd, Bool.and_false, Bool.and_false]; rfl)
      have h4 : card (adjoin (adjoin (fun y => A y && J y) (a + j)) α) ≤ card A := card_mono (fun y hy => by
        rcases adj_cases hy with h4 | h4 <;> rcases adj_cases h4 with h5 | h5
        · exact (and_iff_mk.1 h5).1
        · have := (and_iff_mk.1 h5).1; rwa [hA.add_right hAd] at this
        · have := (and_iff_mk.1 h5).1; rwa [hA.add_right hα] at this
        · have := (and_iff_mk.1 h5).1; rwa [hA.add_right hAd, hA.add_right hα] at this)
      have := h.cJ; omega
    have hB4 := sz4 hAB.sb hB hAB.cb ⟨β, hβ, hβJ⟩
    have axes : (∀ α, A α = true → ∃ e, A e = true ∧ B e = true ∧ J (α + e) = true) →
        Axes J (fun y => A y && J y) (fun y => B y && J y) := by
      intro h2
      refine ⟨sA, sB, fun y hy => (and_iff_mk.1 hy).2, fun y hy => (and_iff_mk.1 hy).2, fun y hy => ?_⟩
      obtain ⟨p, q, hp, hq, e⟩ := hAB.span y
      obtain ⟨t, h3, h4, h5⟩ := h2 p hp
      have e1 : y = p + t + (q + t) := by rw [e]; simp only [ac]
      refine ⟨p + t, q + t, and_mk (hAB.sa.add _ _ hp h3) h5, and_mk (hAB.sb.add _ _ hq h4) ?_, e1⟩
      rw [show q + t = y + (p + t) by rw [e]; simp only [ac]]; exact h.sJ.add _ _ hy h5
    -- flat pieces of the two axes
    have fl : ∀ {C : Subset k} {t w : V k}, IsSub C → C t = true → ∀ {y}, J (y + w + t) = true →
        (C (y + w) = true ↔ (C (y + (w + t)) && J (y + (w + t))) = true) := by
      intro C t w hC ht y h2
      rw [← AbelianWalsh.add_assoc y w t, h2, Bool.and_true, hC.add_right ht]
    -- the values of the two pieces
    have PX : ∀ y, piece S J a y = true ↔ (J y = true ∧ (A (y + (j + x)) = true ∨ B (y + (j + x)) = true)) := by
      intro y; rw [E0, ← h1, AbelianWalsh.add_assoc y j x]
    have PY : ∀ y, (piece S J b y = true ∧ piece S J c (y + j) = true) ↔
        (J y = true ∧ (A (y + (b + x)) = true ∨ B (y + (b + x)) = true)) := by
      intro y; rw [E2, ← h1, AbelianWalsh.add_assoc y b x]
    -- from a coset description to a description by subspaces of `J`
    have two : ∀ {P : V k → Prop} {w t t' : V k}, A t = true → B t' = true → J (w + t) = true →
        J (w + t') = true → (∀ y, P y ↔ (J y = true ∧ (A (y + w) = true ∨ B (y + w) = true))) →
        ∀ y, P y ↔ ((A (y + (w + t)) && J (y + (w + t))) = true ∨ (B (y + (w + t')) && J (y + (w + t'))) = true) := by
      intro P w t t' h2 h3 h4 h5 h6 y
      rw [h6]
      constructor
      · rintro ⟨h7, h8⟩
        rw [← fl hAB.sa h2 (by rw [AbelianWalsh.add_assoc]; exact h.sJ.add _ _ h7 h4),
          ← fl hAB.sb h3 (by rw [AbelianWalsh.add_assoc]; exact h.sJ.add _ _ h7 h5)]
        exact h8
      · intro h7
        have hy : J y = true := by
          rcases h7 with h7 | h7
          · have := (and_iff_mk.1 h7).2; rwa [h.sJ.add_right h4] at this
          · have := (and_iff_mk.1 h7).2; rwa [h.sJ.add_right h5] at this
        refine ⟨hy, ?_⟩
        rw [← fl hAB.sa h2 (by rw [AbelianWalsh.add_assoc]; exact h.sJ.add _ _ hy h4),
          ← fl hAB.sb h3 (by rw [AbelianWalsh.add_assoc]; exact h.sJ.add _ _ hy h5)] at h7
        exact h7
    have oneB : ∀ {P : V k → Prop} {w t' : V k}, B t' = true → J (w + t') = true →
        (∀ y, J y = true → A (y + w) = false) →
        (∀ y, P y ↔ (J y = true ∧ (A (y + w) = true ∨ B (y + w) = true))) →
        ∀ y, P y ↔ (B (y + (w + t')) && J (y + (w + t'))) = true := by
      intro P w t' h3 h5 h2 h6 y
      rw [h6]
      constructor
      · rintro ⟨h7, h8⟩
        rw [← fl hAB.sb h3 (by rw [AbelianWalsh.add_assoc]; exact h.sJ.add _ _ h7 h5)]
        exact h8.resolve_left (by rw [h2 y h7]; exact Bool.false_ne_true)
      · intro h7
        have hy : J y = true := by have := (and_iff_mk.1 h7).2; rwa [h.sJ.add_right h5] at this
        refine ⟨hy, Or.inr ?_⟩
        rwa [← fl hAB.sb h3 (by rw [AbelianWalsh.add_assoc]; exact h.sJ.add _ _ hy h5)] at h7
    by_cases hAK : ∃ α, A α = true ∧ J (α + b) = true
    · -- both axes leave `J ∪ (J + a)`
      have hA4 := sz4 hAB.sa hA hAB.ca hAK
      obtain ⟨α, hα, hαJ⟩ := hAK
      by_cases hD : ∃ t, A t = true ∧ B t = true ∧ J (t + b) = true
      · obtain ⟨t, ht, ht', htJ⟩ := hD
        have ax := axes (fun α hα => by
          rcases cos α with (h2 | h2) | (h2 | h2)
          · exact ⟨0, hAB.sa.zero, hAB.sb.zero, by rw [AbelianWalsh.add_zero]; exact h2⟩
          · exact ⟨_, hA, hB, h2⟩
          · exact ⟨t, ht, ht', by
              have := h.sJ.add _ _ h2 htJ
              rwa [show α + b + (t + b) = α + t by simp only [ac]] at this⟩
          · exact ⟨a + j + t, hAB.sa.add _ _ hA ht, hAB.sb.add _ _ hB ht', by
              have := h.sJ.add _ _ h2 htJ
              rwa [show α + (a + j) + b + (t + b) = α + (a + j + t) by simp only [ac]] at this⟩)
        rcases hx with hx | hx
        · have e1 : J (j + x + 0) = true := by rw [AbelianWalsh.add_zero]; exact h.sJ.add _ _ hj hx
          have e2 : J (b + x + t) = true := by
            rw [show b + x + t = x + (t + b) by simp only [ac]]; exact h.sJ.add _ _ hx htJ
          exact Or.inr (Or.inr ⟨_, _, _, _, ax, hA4, hB4, e1, e2,
            two hAB.sa.zero hAB.sb.zero e1 e1 PX, two ht ht' e2 e2 PY⟩)
        · have e1 : J (j + x + t) = true := by
            rw [show j + x + t = j + ((x + b) + (t + b)) by simp only [ac]]
            exact h.sJ.add _ _ hj (h.sJ.add _ _ hx htJ)
          have e2 : J (b + x + 0) = true := by rw [AbelianWalsh.add_zero, AbelianWalsh.add_comm]; exact hx
          exact Or.inr (Or.inr ⟨_, _, _, _, ax, hA4, hB4, e1, e2,
            two ht ht' e1 e1 PX, two hAB.sa.zero hAB.sb.zero e2 e2 PY⟩)
      · -- the centre stays in `J ∪ (J + a)`
        have noD : ∀ p q, A p = true → J p = true → B q = true → J q = true → α + p = β + q → False := by
          intro p q h2 h3 h4 h5 e
          refine hD ⟨α + p, hAB.sa.add _ _ hα h2, by rw [e]; exact hAB.sb.add _ _ hβ h4, ?_⟩
          rw [show α + p + b = α + b + p by simp only [ac]]; exact h.sJ.add _ _ hαJ h3
        rcases hx with hx | hx
        · refine Or.inl ?_
          have hs : sumS (fun y => A y && J y) (fun y => B y && J y) (α + β) = false := by
            cases h2 : sumS (fun y => A y && J y) (fun y => B y && J y) (α + β)
            · rfl
            · obtain ⟨p, hp, hq⟩ := sumS_iff.1 h2
              have hp := and_iff_mk.1 hp
              have hq := and_iff_mk.1 hq
              exact (noD p _ hp.1 hp.2 hq.1 hq.2 (by simp only [ac])).elim
          obtain ⟨m, hm, hmv, hm0⟩ := exists_lin (sA.sumS sB) hs
          refine ⟨m, α + β, m (j + x), hm, ?_, hmv, fun y hy => ?_⟩
          · have := h.sJ.add _ _ hαJ hβJ
            rwa [show α + b + (β + b) = α + β by simp only [ac]] at this
          · obtain ⟨h2, h3⟩ := (PX y).1 hy
            have h4 : J (y + (j + x)) = true := h.sJ.add _ _ h2 (h.sJ.add _ _ hj hx)
            have h5 : m (y + (j + x)) = false := by
              rcases h3 with h3 | h3
              · exact hm0 _ (sumS_left sB (and_mk h3 h4))
              · exact hm0 _ (sumS_right sA (and_mk h3 h4))
            rw [hm] at h5
            cases h6 : m y <;> cases h7 : m (j + x) <;> rw [h6, h7] at h5 <;> first | rfl | exact Bool.noConfusion h5
        · -- skew position: refuted by a mixed direction
          exfalso
          have pick : ∀ {A B : Subset k}, VP A B → A (a + j) = true → B (a + j) = true →
              ∃ p, A p = true ∧ J p = true ∧ B p = false := by
            intro A B hAB hA hB
            obtain ⟨u, v, hu, hv, hu', hv', huv⟩ := hAB.two_left
            have r : ∀ p, A p = true → B p = false → (J p = true ∨ J (p + (a + j)) = true) →
                ∃ p, A p = true ∧ J p = true ∧ B p = false := by
              intro p h2 h3 h4
              rcases h4 with h4 | h4
              · exact ⟨p, h2, h4, h3⟩
              · exact ⟨_, hAB.sa.add _ _ h2 hA, h4, by rw [hAB.sb.add_right hB, h3]⟩
            rcases cos u with h2 | h2
            · exact r u hu hu' h2
            rcases cos v with h3 | h3
            · exact r v hv hv' h3
            refine r _ (hAB.sa.add _ _ hu hv) huv ?_
            rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;> have h4 := h.sJ.add _ _ h2 h3
            · refine Or.inl ?_; rwa [show u + b + (v + b) = u + v by simp only [ac]] at h4
            · refine Or.inr ?_; rwa [show u + b + (v + (a + j) + b) = u + v + (a + j) by simp only [ac]] at h4
            · refine Or.inr ?_; rwa [show u + (a + j) + b + (v + b) = u + v + (a + j) by simp only [ac]] at h4
            · refine Or.inl ?_; rwa [show u + (a + j) + b + (v + (a + j) + b) = u + v by simp only [ac]] at h4
          obtain ⟨p, hp, hpJ, hpB⟩ := pick hAB hA hB
          obtain ⟨q, hq, hqJ, hqA⟩ := pick hAB.symm hB hA
          have hpq : p + q ≠ 0 := fun e => by rw [add_eq_zero.1 e, hqA] at hp; exact Bool.noConfusion hp
          have hbx : J (b + x) = true := by rw [AbelianWalsh.add_comm]; exact hx
          have y1 := (PY (p + (b + x))).2 ⟨h.sJ.add _ _ hpJ hbx, by
            rw [add_right_cancel']; exact Or.inl hp⟩
          have y2 := (PY (p + (b + x) + (p + q))).2 ⟨h.sJ.add _ _ (h.sJ.add _ _ hpJ hbx) (h.sJ.add _ _ hpJ hqJ), by
            rw [show p + (b + x) + (p + q) + (b + x) = q by simp only [ac]]; exact Or.inr hq⟩
          have nY : ¬ No (piece S J b) (p + q) := fun h2 => h2 _ y1.1 y2.1
          have nZ : ¬ No (piece S J c) (p + q) := fun h2 => h2 _ y1.2 (by
            rw [show p + (b + x) + j + (p + q) = p + (b + x) + (p + q) + j by simp only [ac]]; exact y2.2)
          rcases h.pairs hpq (h.sJ.add _ _ hpJ hqJ) with (h2 | h2 | h2) | ⟨W, w, _, _, hW, _, _, _, _, _, _, h2, _⟩
          · exact nY h2.2
          · exact nY h2.1
          · exact nZ h2.2
          · have h3 := (h2 w).2 (by rw [AbelianWalsh.add_self]; exact hW.zero)
            have e1 : J (j + x + α) = true := by
              rw [show j + x + α = j + ((x + b) + (α + b)) by simp only [ac]]
              exact h.sJ.add _ _ hj (h.sJ.add _ _ hx hαJ)
            have e2 : J (j + x + β) = true := by
              rw [show j + x + β = j + ((x + b) + (β + b)) by simp only [ac]]
              exact h.sJ.add _ _ hj (h.sJ.add _ _ hx hβJ)
            have T := two hα hβ e1 e2 PX
            rw [T, T, and_iff_mk, and_iff_mk, and_iff_mk, and_iff_mk] at h3
            rcases h3 with ⟨h3 | h3, h4 | h4⟩
            · have := hAB.sa.add _ _ (hAB.sa.add _ _ h3.1 h4.1) hp
              rw [show w + (j + x + α) + (w + (p + q) + (j + x + α)) + p = q by simp only [ac], hqA] at this
              exact Bool.noConfusion this
            · exact noD (w + (j + x + α) + p) (w + (p + q) + (j + x + β) + q) (hAB.sa.add _ _ h3.1 hp)
                (h.sJ.add _ _ h3.2 hpJ) (hAB.sb.add _ _ h4.1 hq) (h.sJ.add _ _ h4.2 hqJ) (by simp only [ac])
            · exact noD (w + (p + q) + (j + x + α) + p) (w + (j + x + β) + q) (hAB.sa.add _ _ h4.1 hp)
                (h.sJ.add _ _ h4.2 hpJ) (hAB.sb.add _ _ h3.1 hq) (h.sJ.add _ _ h3.2 hqJ) (by simp only [ac])
            · have := hAB.sb.add _ _ (hAB.sb.add _ _ h3.1 h4.1) hq
              rw [show w + (j + x + β) + (w + (p + q) + (j + x + β)) + q = p by simp only [ac], hpB] at this
              exact Bool.noConfusion this
    · -- the axis `A` stays in `J ∪ (J + a)`
      have AK : ∀ y, A y = true → J y = true ∨ J (y + (a + j)) = true := fun y hy =>
        (cos y).resolve_right (fun h2 => hAK (by
          rcases h2 with h2 | h2
          · exact ⟨y, hy, h2⟩
          · exact ⟨_, hAB.sa.add _ _ hy hA, h2⟩))
      have Aout : ∀ y, J (y + b) = true → A y = false := by
        intro y hy
        cases h2 : A y
        · rfl
        · exact (hAK ⟨y, h2, hy⟩).elim
      have hA2 := szd hAB.sa hA hAB.ca
      rcases hx with hx | hx
      · have ax := axes (fun α hα => by
          rcases AK α hα with h2 | h2
          · exact ⟨0, hAB.sa.zero, hAB.sb.zero, by rw [AbelianWalsh.add_zero]; exact h2⟩
          · exact ⟨_, hA, hB, h2⟩)
        have e1 : J (j + x + 0) = true := by rw [AbelianWalsh.add_zero]; exact h.sJ.add _ _ hj hx
        have e2 : J (b + x + β) = true := by
          rw [show b + x + β = x + (β + b) by simp only [ac]]; exact h.sJ.add _ _ hx hβJ
        refine Or.inr (Or.inl ⟨_, _, _, _, ax, hA2, hB4, e1, e2, two hAB.sa.zero hAB.sb.zero e1 e1 PX,
          oneB hβ e2 (fun y hy => Aout _ ?_) PY⟩)
        rw [show y + (b + x) + b = y + x by simp only [ac]]; exact h.sJ.add _ _ hy hx
      · refine Or.inl ?_
        have e1 : J (j + x + β) = true := by
          rw [show j + x + β = j + ((x + b) + (β + b)) by simp only [ac]]
          exact h.sJ.add _ _ hj (h.sJ.add _ _ hx hβJ)
        have h2 := oneB hβ e1 (fun y hy => Aout _ (by
          rw [show y + (j + x) + b = y + j + (x + b) by simp only [ac]]
          exact h.sJ.add _ _ (h.sJ.add _ _ hy hj) hx)) PX
        obtain ⟨v, hv, hv'⟩ := exists_mem_not (S := J) (T := fun y => B y && J y)
          (by have := h.sJ.card_pos; omega)
        obtain ⟨m, hm, hmv, hm0⟩ := exists_lin sB hv'
        refine ⟨m, v, m (j + x + β), hm, hv, hmv, fun y hy => ?_⟩
        have h5 := hm0 _ ((h2 y).1 hy)
        rw [hm] at h5
        cases h6 : m y <;> cases h7 : m (j + x + β) <;> rw [h6, h7] at h5 <;> first | rfl | exact Bool.noConfusion h5
  have h1' : ∀ y, (A (y + x) = true ∨ B (y + x) = true) ↔ (S y = true ∧ S (y + (a + j)) = true) :=
    fun y => by rw [← h1, vset_iff]
  -- choose the centre and the axis that leaves `J ∪ (J + a)`
  obtain ⟨x', hx', h2⟩ : ∃ x', (J x' = true ∨ J (x' + b) = true) ∧
      ∀ y, (A (y + x') = true ∨ B (y + x') = true) ↔ (S y = true ∧ S (y + (a + j)) = true) := by
    have h3 : ∀ y, (A (y + (x + (a + j))) = true ∨ B (y + (x + (a + j))) = true) ↔
        (S y = true ∧ S (y + (a + j)) = true) := fun y => by
      rw [← AbelianWalsh.add_assoc y, hAB.sa.add_right hA, hAB.sb.add_right hB, h1']
    rcases cos x with (h2 | h2) | (h2 | h2)
    · exact ⟨x, Or.inl h2, h1'⟩
    · exact ⟨_, Or.inl h2, h3⟩
    · exact ⟨x, Or.inr h2, h1'⟩
    · exact ⟨_, Or.inr h2, h3⟩
  obtain ⟨p, q, hp, hq, e⟩ := hAB.span b
  have leave : (∃ β, B β = true ∧ J (β + b) = true) ∨ ∃ α, A α = true ∧ J (α + b) = true := by
    rcases cos p with (h3 | h3) | (h3 | h3)
    · exact Or.inl ⟨q, hq, by rw [e, show q + (p + q) = p by simp only [ac]]; exact h3⟩
    · exact Or.inl ⟨q + (a + j), hAB.sb.add _ _ hq hB, by
        rw [e, show q + (a + j) + (p + q) = p + (a + j) by simp only [ac]]; exact h3⟩
    · exact Or.inr ⟨p, hp, h3⟩
    · exact Or.inr ⟨_, hAB.sa.add _ _ hp hA, h3⟩
  rcases leave with h3 | h3
  · exact main hAB hA hB h2 hx' h3
  · exact main hAB.symm hB hA (fun y => by rw [← h2, Or.comm]) hx' h3

end
end AbelianWalsh
