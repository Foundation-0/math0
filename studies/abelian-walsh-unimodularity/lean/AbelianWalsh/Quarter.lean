import AbelianWalsh.InVSet

/-
A nondegenerate set with neither colour inside a V-set, which contains a flat `J` of codimension two.
The three other cosets of `J` meet the set in three subsets of `J`; this file translates the shape of the
projections into statements about those three subsets.
-/

namespace AbelianWalsh

/-- `S ∩ (S + c)` lies in an affine hyperplane parallel to `c`, or is a V-set with `c` in its centre. -/
def Inter {k : Nat} (S : Subset k) (c : V k) : Prop :=
  (∃ l v e, Lin l ∧ l v = true ∧ l c = false ∧ ∀ x, S x = true → S (x + c) = true → l x = e) ∨
  ∃ x A B, VP A B ∧ A c = true ∧ B c = true ∧
    ∀ y, vset x A B y = true ↔ (S y = true ∧ S (y + c) = true)

/-- Nondegenerate, with neither colour inside a V-set. -/
structure Core {k : Nat} (S : Subset k) : Prop where
  hk : 6 ≤ k
  inter : ∀ c, c ≠ 0 → Inter S c
  inter' : ∀ c, c ≠ 0 → Inter (comp S) c
  hyp : ∀ l v e b, Lin l → l v = true → ∃ x, l x = e ∧ S x = b
  period : ∀ c, c ≠ 0 → ∃ x, S x ≠ S (x + c)

theorem Good.core {k : Nat} {S : Subset k} (hk : 6 ≤ k) (h : Good S)
    (h1 : ∀ x A B, VP A B → ∃ y, S y = true ∧ vset x A B y = false)
    (h2 : ∀ x A B, VP A B → ∃ y, S y = false ∧ vset x A B y = false) : Core S where
  hk := hk
  inter c hc := by
    rcases h.inter hc with h3 | ⟨x, A, B, h3, ha, hb, h4⟩ | ⟨x, A, B, h3, _, _, h4⟩
    · exact Or.inl h3
    · exact Or.inr ⟨x, A, B, h3, ha, hb, fun y => by rw [h4, Bool.and_eq_true]⟩
    · obtain ⟨y, hy, hy'⟩ := h2 x A B h3
      rw [h4, hy] at hy'; exact Bool.noConfusion hy'
  inter' c hc := by
    rcases h.compl.inter hc with h3 | ⟨x, A, B, h3, ha, hb, h4⟩ | ⟨x, A, B, h3, _, _, h4⟩
    · exact Or.inl h3
    · exact Or.inr ⟨x, A, B, h3, ha, hb, fun y => by rw [h4, Bool.and_eq_true]⟩
    · obtain ⟨y, hy, hy'⟩ := h1 x A B h3
      rw [h4] at hy'; unfold comp at hy'; rw [hy] at hy'; exact Bool.noConfusion hy'
  hyp := h.hyp
  period := h.period

theorem Core.compl {k : Nat} {S : Subset k} (h : Core S) : Core (comp S) where
  hk := h.hk
  inter := h.inter'
  inter' c hc := by
    rw [show comp (comp S) = S from funext fun y => Bool.not_not _]; exact h.inter c hc
  hyp l v e b hl hv := by
    obtain ⟨x, hx, hS⟩ := h.hyp l v e (!b) hl hv
    exact ⟨x, hx, by unfold comp; rw [hS, Bool.not_not]⟩
  period c hc := by
    obtain ⟨x, hx⟩ := h.period c hc
    exact ⟨x, fun e => hx (by unfold comp at e; exact Bool.not_inj e)⟩

theorem Inter.translate {k : Nat} {S : Subset k} {c : V k} (h : Inter S c) (b : V k) :
    Inter (fun x => S (x + b)) c := by
  have sw : ∀ y, y + c + b = y + b + c := fun y => by simp only [ac]
  rcases h with ⟨l, v, e, hl, hv, hc, h⟩ | ⟨x, A, B, h, ha, hb, h1⟩
  · refine Or.inl ⟨l, v, e ^^ l b, hl, hv, hc, fun x h1 h2 => ?_⟩
    have := h (x + b) h1 (by rw [← sw]; exact h2)
    rw [hl] at this
    rw [← this]; cases l x <;> cases l b <;> rfl
  · refine Or.inr ⟨x + b, A, B, h, ha, hb, fun y => ?_⟩
    show _ ↔ (S (y + b) = true ∧ S (y + c + b) = true)
    rw [sw, ← h1]; unfold vset
    rw [show y + (x + b) = y + b + x by simp only [ac]]

theorem Core.translate {k : Nat} {S : Subset k} (h : Core S) (b : V k) : Core (fun x => S (x + b)) where
  hk := h.hk
  inter c hc := (h.inter c hc).translate b
  inter' c hc := (h.inter' c hc).translate b
  hyp l v e d hl hv := by
    obtain ⟨x, hx, hS⟩ := h.hyp l v (e ^^ l b) d hl hv
    exact ⟨x + b, by rw [hl, hx]; cases e <;> cases l b <;> rfl, by
      show S (x + b + b) = d; rw [add_right_cancel', hS]⟩
  period c hc := by
    obtain ⟨x, hx⟩ := h.period c hc
    exact ⟨x + b, by
      show S (x + b + b) ≠ S (x + b + c + b)
      rw [add_right_cancel', show x + b + c + b = x + c by simp only [ac]]; exact hx⟩

/-! ## Small tools -/

section
variable {k : Nat} {S J A B X Y Z : Subset k} {a b c : V k}

/-- No two points of `X` differ by `c`. -/
def No (X : Subset k) (c : V k) : Prop := ∀ y, X y = true → X (y + c) = true → False

theorem two_disj {C : Subset k} (h : ∀ y, X y = true → C y = true) (hc : ∀ y, C (y + c) = C y)
    (h0 : No X c) : 2 * card X ≤ card C ∧
      (2 * card X = card C → ∀ y, C y = true → X y = false → X (y + c) = true) := by
  have h1 : card (fun y => X y || X (y + c)) = 2 * card X := by
    rw [card_union_disj (fun y => h0 y), card_translate]; omega
  have h2 : ∀ y, (X y || X (y + c)) = true → C y = true := fun y hy => by
    rw [Bool.or_eq_true] at hy
    exact hy.elim (h y) (fun h3 => by rw [← hc]; exact h _ h3)
  refine ⟨by rw [← h1]; exact card_mono h2, fun h3 y h4 h5 => ?_⟩
  cases h6 : X (y + c)
  · have := card_lt h2 h4 (by rw [h5, h6]; rfl); omega
  · rfl

/-- Sum of two subspaces. -/
def sumS (A B : Subset k) : Subset k := fun x => decide (∃ a, A a = true ∧ B (x + a) = true)

theorem sumS_iff {x : V k} : sumS A B x = true ↔ ∃ a, A a = true ∧ B (x + a) = true := decide_eq_true_iff

theorem IsSub.sumS (hA : IsSub A) (hB : IsSub B) : IsSub (sumS A B) :=
  ⟨sumS_iff.2 ⟨0, hA.zero, by rw [AbelianWalsh.add_zero]; exact hB.zero⟩, fun x y hx hy => by
    obtain ⟨a, ha, ha'⟩ := sumS_iff.1 hx
    obtain ⟨b, hb, hb'⟩ := sumS_iff.1 hy
    refine sumS_iff.2 ⟨a + b, hA.add _ _ ha hb, ?_⟩
    rw [show x + y + (a + b) = x + a + (y + b) by simp only [ac]]; exact hB.add _ _ ha' hb'⟩

theorem sumS_left (hB : IsSub B) {x : V k} (h : A x = true) : sumS A B x = true :=
  sumS_iff.2 ⟨x, h, by rw [AbelianWalsh.add_self]; exact hB.zero⟩

theorem sumS_right (hA : IsSub A) {x : V k} (h : B x = true) : sumS A B x = true :=
  sumS_iff.2 ⟨0, hA.zero, by rw [AbelianWalsh.add_zero]; exact h⟩

theorem and_mk {p q : Bool} (hp : p = true) (hq : q = true) : (p && q) = true := by rw [hp, hq]; rfl

/-- A subspace of codimension two inside a V-set is one of the two flats. -/
theorem VP.flat (h : VP A B) (hJ : IsSub J) (cJ : 4 * card J = 2 ^ k) {x : V k}
    (hin : ∀ y, J y = true → A (y + x) = true ∨ B (y + x) = true) :
    J x = true ∧ ((∀ y, A y = J y) ∨ ∀ y, B y = J y) := by
  have eqJ : ∀ {A : Subset k}, IsSub A → 4 * card A ≤ 2 ^ k → (∀ y, J y = true → A (y + x) = true) →
      J x = true ∧ ∀ y, A y = J y := by
    intro A hA cA h1
    have h0 := h1 0 hJ.zero
    rw [AbelianWalsh.zero_add] at h0
    have h2 : ∀ y, J y = true → A y = true := fun y hy => by have := h1 y hy; rwa [hA.add_right h0] at this
    have h3 : ∀ y, A y = J y := fun y => by
      cases hy : J y
      · cases hy' : A y
        · rfl
        · have := AbelianWalsh.card_lt h2 hy' hy; omega
      · exact h2 y hy
    exact ⟨by rw [← h3]; exact h0, h3⟩
  by_cases hA : ∀ y, J y = true → A (y + x) = true
  · exact (eqJ h.sa h.ca hA).imp_right Or.inl
  by_cases hB : ∀ y, J y = true → B (y + x) = true
  · exact (eqJ h.sb h.cb hB).imp_right Or.inr
  exfalso
  have get : ∀ {A : Subset k}, (¬ ∀ y, J y = true → A (y + x) = true) →
      ∃ y, J y = true ∧ A (y + x) = false := by
    intro A h1
    by_cases h2 : ∃ y, J y = true ∧ A (y + x) = false
    · exact h2
    · exact (h1 (fun y hy => by
        cases h3 : A (y + x)
        · exact (h2 ⟨y, hy, h3⟩).elim
        · rfl)).elim
  obtain ⟨y1, h1, h1'⟩ := get hA
  obtain ⟨y2, h2, h2'⟩ := get hB
  have h3 := (hin y1 h1).resolve_left (by rw [h1']; exact Bool.false_ne_true)
  have h4 : ∀ d, J d = true → adjoin (fun y => A y && B y) (y1 + y2) d = true := by
    intro d hd
    have h5 := (hin y2 h2).resolve_right (by rw [h2']; exact Bool.false_ne_true)
    have e1 : ∀ y : V k, y + d + x = y + x + d := fun y => by simp only [ac]
    have h6 := hin _ (hJ.add _ _ h1 hd)
    have h7 := hin _ (hJ.add _ _ h2 hd)
    rw [e1, h.sb.add_left h3] at h6
    rw [e1, h.sa.add_left h5] at h7
    unfold adjoin
    rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true]
    cases h8 : A d
    · have h9 := h7.resolve_left (by rw [h8]; exact Bool.false_ne_true)
      have h10 : B d = false := by
        cases h10 : B d
        · rfl
        · rw [h.sb.add_right h10, h2'] at h9; exact Bool.noConfusion h9
      have h11 := h6.resolve_right (by rw [h10]; exact Bool.false_ne_true)
      refine Or.inr ⟨?_, ?_⟩
      · have := h.sa.add _ _ h11 h5
        rwa [show y1 + x + d + (y2 + x) = d + (y1 + y2) by simp only [ac]] at this
      · have := h.sb.add _ _ h9 h3
        rwa [show y2 + x + d + (y1 + x) = d + (y1 + y2) by simp only [ac]] at this
    · refine Or.inl ⟨rfl, ?_⟩
      exact h6.resolve_left (by rw [h.sa.add_right h8, h1']; exact Bool.false_ne_true)
  have h5 := card_mono h4
  have h6 := card_adjoin_le (fun y => A y && B y) (y1 + y2)
  have h7 := card_mul h.sa h.sb (IsSub.univ k) (fun _ _ => rfl) (fun _ _ => rfl) (fun x _ => h.span x)
  rw [card_univ] at h7
  have h8 : card A * card B ≤ card J * card J := Nat.mul_le_mul (by have := h.ca; omega) (by have := h.cb; omega)
  have h9 : card J * (4 * card (fun x => A x && B x)) ≤ card J * card J := by
    rw [← Nat.mul_assoc, Nat.mul_comm (card J) 4, cJ, ← h7]; exact h8
  have := Nat.le_of_mul_le_mul_left h9 hJ.card_pos
  have := hJ.card_pos
  omega

/-! ## The setting -/

/-- `J ⊆ S` has codimension two and `a`, `b`, `c = a + b` represent its other cosets. -/
structure Quarter (S J : Subset k) (a b c : V k) : Prop where
  core : Core S
  sJ : IsSub J
  cJ : 4 * card J = 2 ^ k
  full : ∀ y, J y = true → S y = true
  ha : J a = false
  hb : J b = false
  hc : J c = false
  sum : a + b = c

/-- The piece of `S` in the coset `J + a`, moved into `J`. -/
def piece (S J : Subset k) (a : V k) : Subset k := fun y => J y && S (y + a)

theorem piece_iff {y : V k} : piece S J a y = true ↔ (J y = true ∧ S (y + a) = true) := by
  unfold piece; rw [Bool.and_eq_true]

theorem Quarter.swap (h : Quarter S J a b c) : Quarter S J b a c :=
  ⟨h.core, h.sJ, h.cJ, h.full, h.hb, h.ha, h.hc, by rw [AbelianWalsh.add_comm]; exact h.sum⟩

theorem Quarter.rot (h : Quarter S J a b c) : Quarter S J b c a :=
  ⟨h.core, h.sJ, h.cJ, h.full, h.hb, h.hc, h.ha, by rw [← h.sum]; simp only [ac]⟩

theorem Quarter.cosets (h : Quarter S J a b c) (y : V k) :
    J y = true ∨ J (y + a) = true ∨ J (y + b) = true ∨ J (y + c) = true := by
  have h1 := h.sJ.card_adj h.ha
  have h2 : adjoin J a b = false := by
    unfold adjoin; rw [h.hb, AbelianWalsh.add_comm, h.sum, h.hc]; rfl
  have h3 := (h.sJ.adj a).card_adj h2
  have h4 : adjoin (adjoin J a) b y = true := by
    cases h5 : adjoin (adjoin J a) b y
    · have := card_lt (S := adjoin (adjoin J a) b) (T := fun _ => true) (fun _ _ => rfl) rfl h5
      rw [card_univ, h3, h1] at this
      have := h.cJ; omega
    · rfl
  rcases adj_cases h4 with h5 | h5 <;> rcases adj_cases h5 with h6 | h6
  · exact Or.inl h6
  · exact Or.inr (Or.inl h6)
  · exact Or.inr (Or.inr (Or.inl h6))
  · exact Or.inr (Or.inr (Or.inr (by rw [← h.sum, show y + (a + b) = y + b + a by simp only [ac]]; exact h6)))

theorem Quarter.size (h : Quarter S J a b c) : 16 ≤ card J := by
  have h1 : 2 ^ 6 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) h.core.hk
  have := h.cJ; omega

/-- Flats of equal direction in the three cosets: the shape of the pairs in a direction of `J`. -/
def Fat (J X Y Z : Subset k) (d : V k) : Prop :=
  ∃ W x y z, IsSub W ∧ (∀ t, W t = true → J t = true) ∧ W d = true ∧ 4 * card W ≤ card J ∧
    J x = true ∧ J y = true ∧ J z = true ∧
    (∀ t, (X t = true ∧ X (t + d) = true) ↔ W (t + x) = true) ∧
    (∀ t, (Y t = true ∧ Y (t + d) = true) ↔ W (t + y) = true) ∧
    (∀ t, (Z t = true ∧ Z (t + d) = true) ↔ W (t + z) = true)

/-- **Directions inside `J`.** -/
theorem Quarter.pairs (h : Quarter S J a b c) {d : V k} (hd : d ≠ 0) (hdJ : J d = true) :
    ((No (piece S J a) d ∧ No (piece S J b) d) ∨ (No (piece S J b) d ∧ No (piece S J c) d) ∨
      (No (piece S J a) d ∧ No (piece S J c) d)) ∨
    Fat J (piece S J a) (piece S J b) (piece S J c) d := by
  have sh : ∀ a t : V k, t + d + a = t + a + d := fun a t => by simp only [ac]
  rcases h.core.inter d hd with ⟨l, v, e, hl, hv, _, h1⟩ | ⟨x, A, B, hAB, hA, hB, h1⟩
  · refine Or.inl ?_
    have e0 : e = false := by
      have := h1 0 (h.full 0 h.sJ.zero) (by rw [AbelianWalsh.zero_add]; exact h.full d hdJ)
      rw [hl.zero] at this; exact this.symm
    subst e0
    have lJ : ∀ y, J y = true → l y = false := fun y hy =>
      h1 y (h.full y hy) (h.full _ (h.sJ.add _ _ hy hdJ))
    have no : ∀ a, l a = true → No (piece S J a) d := by
      intro a ha y hy hy'
      rw [piece_iff] at hy hy'
      have := h1 (y + a) hy.2 (by rw [← sh]; exact hy'.2)
      rw [hl, lJ y hy.1, ha] at this; exact Bool.noConfusion this
    have lc : l c = (l a ^^ l b) := by rw [← h.sum, hl]
    cases ha : l a <;> cases hb : l b <;> rw [ha, hb] at lc
    · exfalso
      have key : ∀ {a}, J (v + a) = true → l a = false → False := fun {a} h2 h3 => by
        have := lJ _ h2; rw [hl, hv, h3] at this; exact Bool.noConfusion this
      rcases h.cosets v with h2 | h2 | h2 | h2
      · rw [lJ v h2] at hv; exact Bool.noConfusion hv
      · exact key h2 ha
      · exact key h2 hb
      · exact key h2 lc
    · exact Or.inr (Or.inl ⟨no b hb, no c lc⟩)
    · exact Or.inr (Or.inr ⟨no a ha, no c lc⟩)
    · exact Or.inl ⟨no a ha, no b hb⟩
  · refine Or.inr ?_
    have main : ∀ {A B : Subset k}, VP A B → B d = true → (∀ y, A y = J y) → J x = true →
        (∀ y, (A (y + x) = true ∨ B (y + x) = true) ↔ (S y = true ∧ S (y + d) = true)) →
        Fat J (piece S J a) (piece S J b) (piece S J c) d := by
      intro A B hAB hB hA hx h1
      have h2 := card_mul hAB.sa hAB.sb (IsSub.univ k) (fun _ _ => rfl) (fun _ _ => rfl)
        (fun x _ => hAB.span x)
      rw [card_univ, card_congr hA, ← h.cJ] at h2
      have h3 : card (fun y => A y && B y) = card (fun y => B y && J y) :=
        card_congr (fun y => by rw [hA, Bool.and_comm])
      rw [h3, Nat.mul_right_comm, Nat.mul_comm] at h2
      have h4 : card B = 4 * card (fun y => B y && J y) :=
        Nat.eq_of_mul_eq_mul_right h.sJ.card_pos h2
      have rep : ∀ a, J a = false → ∃ w, J w = true ∧
          ∀ t, (piece S J a t = true ∧ piece S J a (t + d) = true) ↔ (B (t + w) && J (t + w)) = true := by
        intro a ha
        obtain ⟨p, q, hp, hq, e⟩ := hAB.span a
        rw [hA] at hp
        refine ⟨p + x, h.sJ.add _ _ hp hx, fun t => ?_⟩
        rw [piece_iff, piece_iff, sh]
        have e1 : B (t + (p + x)) = B (t + a + x) := by
          rw [← hAB.sb.add_right hq (t + (p + x))]; congr 1; rw [e]; simp only [ac]
        constructor
        · rintro ⟨⟨h5, h6⟩, _, h7⟩
          rw [Bool.and_eq_true, e1]
          refine ⟨((h1 _).2 ⟨h6, h7⟩).resolve_left (fun h8 => ?_), h.sJ.add _ _ h5 (h.sJ.add _ _ hp hx)⟩
          rw [hA, h.sJ.add_right hx, h.sJ.add_left h5, ha] at h8; exact Bool.noConfusion h8
        · intro h5
          rw [Bool.and_eq_true, e1, h.sJ.add_right (h.sJ.add _ _ hp hx)] at h5
          have := (h1 _).1 (Or.inr h5.1)
          exact ⟨⟨h5.2, this.1⟩, h.sJ.add _ _ h5.2 hdJ, this.2⟩
      obtain ⟨w1, r1, r1'⟩ := rep a h.ha
      obtain ⟨w2, r2, r2'⟩ := rep b h.hb
      obtain ⟨w3, r3, r3'⟩ := rep c h.hc
      refine ⟨fun y => B y && J y, w1, w2, w3, hAB.sb.inter h.sJ, fun t ht => (Bool.and_eq_true _ _ ▸ ht).2,
        and_mk hB hdJ, ?_, r1, r2, r3, r1', r2', r3'⟩
      rw [← h4]; have := hAB.cb; have := h.cJ; omega
    have h2 := hAB.flat h.sJ h.cJ (x := x) (fun y hy => vset_iff.1 ((h1 y).2 ⟨h.full y hy,
      h.full _ (h.sJ.add _ _ hy hdJ)⟩))
    rcases h2 with ⟨hx, h2 | h2⟩
    · exact main hAB hB h2 hx (fun y => by rw [← h1, vset_iff])
    · exact main hAB.symm hA h2 hx (fun y => by rw [← h1, vset_iff, Or.comm])

/-! ## Two parallel flats of opposite colours -/

/-- `S` is a hyperplane with one point exchanged for a point outside it. -/
def Exchanged (S : Subset k) : Prop :=
  ∃ l p q, Lin l ∧ l p = false ∧ l q = true ∧ ∀ y, S y = if l y then decide (y = q) else !decide (y = p)

/-- Two sum-free classes cannot share the seven nonzero sums of three independent vectors. -/
theorem two_colour {P Q : V k → Prop}
    (p : ∀ d e, J d = true → J e = true → P d → P e → P (d + e) → False)
    (q : ∀ d e, J d = true → J e = true → Q d → Q e → Q (d + e) → False) {u v w : V k}
    (hu : J u = true) (hv : J v = true) (hw : J w = true) (tw : P w ∨ Q w) (tuw : P (u + w) ∨ Q (u + w))
    (tvw : P (v + w) ∨ Q (v + w)) (tuvw : P (u + v + w) ∨ Q (u + v + w)) (hJ : IsSub J)
    (tuv : P (u + v) ∨ Q (u + v)) (pu : P u) (pv : P v) : False := by
  have quv := tuv.resolve_left (p u v hu hv pu pv)
  have huw := hJ.add _ _ hu hw
  have hvw := hJ.add _ _ hv hw
  have main : ∀ {u v}, J u = true → J v = true → P u → P v → P (u + w) → Q (u + v) →
      (P (u + v + w) ∨ Q (u + v + w)) → False := by
    intro u v hu hv pu pv h1 quv t
    have qw := tw.resolve_left (fun h2 => p u w hu hw pu h2 h1)
    have h3 := t.resolve_right (fun h2 => q _ _ (hJ.add _ _ hu hv) hw quv qw h2)
    exact p v (u + w) hv (hJ.add _ _ hu hw) pv h1 (by
      rw [show v + (u + w) = u + v + w by simp only [ac]]; exact h3)
  rcases tuw with h1 | h1
  · exact main hu hv pu pv h1 quv tuvw
  · rcases tvw with h2 | h2
    · exact main hv hu pv pu h2 (by rw [AbelianWalsh.add_comm]; exact quv)
        (by rw [AbelianWalsh.add_comm v u]; exact tuvw)
    · exact q _ _ huw hvw h1 h2 (by rw [show u + w + (v + w) = u + v by simp only [ac]]; exact quv)

/-- **Opposite parallel flats.**  If `J ⊆ S` and `J + c` misses `S` then `S` is an exchanged hyperplane. -/
theorem Quarter.exchanged (h : Quarter S J a b c) (h0 : ∀ y, J (y + c) = true → S y = false) :
    Exchanged S := by
  have JJ := h.size
  -- the complement, moved so that it contains `J`
  have h' : Quarter (fun y => comp S (y + c)) J a b c :=
    ⟨h.core.compl.translate c, h.sJ, h.cJ, fun y hy => by
      show (!S (y + c)) = true
      rw [h0 _ (by rw [add_right_cancel']; exact hy)]; rfl, h.ha, h.hb, h.hc, h.sum⟩
  have ac' : ∀ t, t + a + c = t + b := fun t => by rw [← h.sum]; simp only [ac]
  have bc' : ∀ t, t + b + c = t + a := fun t => by rw [← h.sum]; simp only [ac]
  -- each direction is free of pairs in one of the two parts
  have n : ∀ d, d ≠ 0 → J d = true → No (piece S J a) d ∨ No (piece S J b) d := by
    intro d hd hdJ
    rcases h.pairs hd hdJ with (h1 | h1 | h1) | ⟨W, x, y, z, hW, _, _, _, _, _, hz, _, _, h1⟩
    · exact Or.inl h1.1
    · exact Or.inr h1.1
    · exact Or.inl h1.1
    · have := (h1 z).2 (by rw [AbelianWalsh.add_self]; exact hW.zero)
      have := piece_iff.1 this.1
      rw [h0 _ (by rw [add_right_cancel']; exact this.1)] at this; exact Bool.noConfusion this.2
  have m : ∀ d, d ≠ 0 → J d = true → No (fun y => J y && !S (y + a)) d ∨ No (fun y => J y && !S (y + b)) d := by
    intro d hd hdJ
    have e1 : piece (fun y => comp S (y + c)) J a = fun y => J y && !S (y + b) := by
      funext y; show (J y && !S (y + a + c)) = _; rw [ac']
    have e2 : piece (fun y => comp S (y + c)) J b = fun y => J y && !S (y + a) := by
      funext y; show (J y && !S (y + b + c)) = _; rw [bc']
    rcases h'.pairs hd hdJ with (h1 | h1 | h1) | ⟨W, x, y, z, hW, _, _, _, _, _, hz, _, _, h1⟩
    · rw [e2] at h1; exact Or.inl h1.2
    · rw [e2] at h1; exact Or.inl h1.1
    · rw [e1] at h1; exact Or.inr h1.1
    · have := (h1 z).2 (by rw [AbelianWalsh.add_self]; exact hW.zero)
      have := piece_iff.1 this.1
      have h2 : (!S (z + c + c)) = true := this.2
      rw [add_right_cancel', h.full z this.1] at h2; exact Bool.noConfusion h2
  have sa := card_split J (fun y => S (y + a))
  have sb := card_split J (fun y => S (y + b))
  have half : ∀ (f : V k → Bool) {d}, J d = true → No (fun y => J y && f y) d →
      2 * card (fun y => J y && f y) ≤ card J := fun f {d} hdJ h1 =>
    (two_disj (C := J) (fun y hy => (Bool.and_eq_true _ _ ▸ hy).1) (h.sJ.add_right hdJ) h1).1
  have uniq : ∀ (f : V k → Bool), (∀ d, d ≠ 0 → J d = true → No (fun y => J y && f y) d) →
      ∀ y z, J y = true → f y = true → J z = true → f z = true → y = z := by
    intro f h1 y z hy hy' hz hz'
    by_cases h2 : y = z
    · exact h2
    · exact (h1 (y + z) (add_ne_zero h2) (h.sJ.add _ _ hy hz) y (and_mk hy hy')
        (by rw [add_cancel]; exact and_mk hz hz')).elim
  -- one point in `J + a`, one missing in `J + b`
  have fin : ∀ {a b : V k}, Quarter S J a b c →
      (∀ d, d ≠ 0 → J d = true → No (fun y => J y && S (y + a)) d) →
      (∀ d, d ≠ 0 → J d = true → No (fun y => J y && !S (y + b)) d) → Exchanged S := by
    intro a b h h1 h2
    have u1 := uniq _ h1
    have u2 := uniq _ h2
    have hl := lin_of_big (h.sJ.adj b) (by have := h.sJ.card_adj h.hb; have := h.cJ; have := h.sJ.card_pos; omega)
    have la : (!adjoin J b a) = true := by
      unfold adjoin; rw [h.ha, h.sum, h.hc]; rfl
    have ca : c + b = a := by rw [← h.sum, add_right_cancel']
    have lcase : ∀ y, (!adjoin J b y) = true → J (y + a) = true ∨ J (y + c) = true := by
      intro y hy
      rw [Bool.not_eq_true'] at hy
      have := adj_false hy
      rcases h.cosets y with h3 | h3 | h3 | h3
      · rw [h3] at this; exact Bool.noConfusion this.1
      · exact Or.inl h3
      · rw [h3] at this; exact Bool.noConfusion this.2
      · exact Or.inr h3
    obtain ⟨q, hq, hqS⟩ := h.core.hyp _ a true true hl la
    obtain ⟨p, hp, hpS⟩ := h.core.hyp _ a false false hl la
    have hqa : J (q + a) = true := (lcase q hq).resolve_right (fun h3 => by
      rw [h0 q h3] at hqS; exact Bool.noConfusion hqS)
    have hp' : adjoin J b p = true := by
      cases h3 : adjoin J b p
      · have h4 : (!adjoin J b p) = false := hp
        rw [h3] at h4; exact Bool.noConfusion h4
      · rfl
    have hpb : J (p + b) = true := (adj_cases hp').resolve_left (fun h3 => by
      rw [h.full p h3] at hpS; exact Bool.noConfusion hpS)
    refine ⟨_, p, q, hl, hp, hq, fun y => ?_⟩
    cases hy : adjoin J b y
    · show S y = decide (y = q)
      cases hyS : S y
      · exact (decide_eq_false (fun e => by rw [e, hqS] at hyS; exact Bool.noConfusion hyS)).symm
      · refine (decide_eq_true ?_).symm
        have hya := (lcase y (by rw [hy]; rfl)).resolve_right (fun h3 => by
          rw [h0 y h3] at hyS; exact Bool.noConfusion hyS)
        have := u1 (y + a) (q + a) hya (by rw [add_right_cancel', hyS]) hqa (by rw [add_right_cancel', hqS])
        rw [← add_right_cancel' y a, this, add_right_cancel']
    · show S y = !decide (y = p)
      cases hyS : S y
      · have hyb := (adj_cases hy).resolve_left (fun h3 => by
          rw [h.full y h3] at hyS; exact Bool.noConfusion hyS)
        have := u2 (y + b) (p + b) hyb (by rw [add_right_cancel', hyS]; rfl) hpb
          (by rw [add_right_cancel', hpS]; rfl)
        rw [decide_eq_true (show y = p by rw [← add_right_cancel' y b, this, add_right_cancel'])]; rfl
      · rw [decide_eq_false (fun e => by rw [e, hpS] at hyS; exact Bool.noConfusion hyS)]; rfl
  obtain ⟨d0, hd0, hd0'⟩ := exists_mem_not (S := J) (T := fun x => decide (x = 0)) (by rw [card_zero]; omega)
  have hd00 : d0 ≠ 0 := of_decide_eq_false hd0'
  rcases Nat.lt_trichotomy (2 * card (fun y => J y && S (y + a))) (card J) with h1 | h1 | h1
  · -- few points in `J + a`
    have h2 : ∀ d, d ≠ 0 → J d = true → No (fun y => J y && !S (y + b)) d := fun d hd hdJ =>
      (m d hd hdJ).resolve_left (fun h3 => by have := half _ hdJ h3; omega)
    have h3 := uniq _ h2
    have h4 : card (fun y => J y && !S (y + b)) ≤ 1 := by
      by_cases h5 : ∃ y, J y = true ∧ (!S (y + b)) = true
      · obtain ⟨y0, h6, h7⟩ := h5
        rw [← card_zero k, ← card_translate (fun x => decide (x = 0)) y0]
        exact card_mono (fun y hy => by
          rw [Bool.and_eq_true] at hy
          exact decide_eq_true (add_eq_zero.2 (h3 y y0 hy.1 hy.2 h6 h7)))
      · rw [card_congr (T := fun _ => false), card_empty]
        · exact Nat.zero_le _
        · intro y
          cases h6 : (J y && !S (y + b))
          · rfl
          · rw [Bool.and_eq_true] at h6; exact (h5 ⟨y, h6⟩).elim
    exact fin h (fun d hd hdJ => (n d hd hdJ).resolve_right (fun h5 => by
      have := half _ hdJ h5; omega)) h2
  · -- both parts are exactly half: impossible
    exfalso
    have h1b : 2 * card (fun y => J y && S (y + b)) = card J := by
      rcases Nat.lt_trichotomy (2 * card (fun y => J y && S (y + b))) (card J) with h2 | h2 | h2
      · have h3 : ∀ d, d ≠ 0 → J d = true → No (fun y => J y && !S (y + a)) d := fun d hd hdJ =>
          (m d hd hdJ).resolve_right (fun h3 => by have := half _ hdJ h3; omega)
        have h4 := uniq _ h3
        have : card (fun y => J y && !S (y + a)) ≤ 1 := by
          obtain ⟨y0, h6, _⟩ := exists_mem_not (S := fun y => J y && !S (y + a)) (T := fun _ => false)
            (by rw [card_empty]; omega)
          rw [Bool.and_eq_true] at h6
          rw [← card_zero k, ← card_translate (fun x => decide (x = 0)) y0]
          exact card_mono (fun y hy => by
            rw [Bool.and_eq_true] at hy
            exact decide_eq_true (add_eq_zero.2 (h4 y y0 hy.1 hy.2 h6.1 h6.2)))
        omega
      · exact h2
      · have h3 : ∀ d, d ≠ 0 → J d = true → No (fun y => J y && S (y + a)) d := fun d hd hdJ =>
          (n d hd hdJ).resolve_right (fun h3 => by have := half _ hdJ h3; omega)
        have h4 := uniq _ h3
        have : card (fun y => J y && S (y + a)) ≤ 1 := by
          obtain ⟨y0, h6, _⟩ := exists_mem_not (S := fun y => J y && S (y + a)) (T := fun _ => false)
            (by rw [card_empty]; omega)
          rw [Bool.and_eq_true] at h6
          rw [← card_zero k, ← card_translate (fun x => decide (x = 0)) y0]
          exact card_mono (fun y hy => by
            rw [Bool.and_eq_true] at hy
            exact decide_eq_true (add_eq_zero.2 (h4 y y0 hy.1 hy.2 h6.1 h6.2)))
        omega
    -- two directions without pairs have a sum with pairs
    have rule : ∀ (a : V k), 2 * card (fun y => J y && S (y + a)) = card J → ∀ d e, J d = true →
        J e = true → No (piece S J a) d → No (piece S J a) e → No (piece S J a) (d + e) → False := by
      intro a h2 d e hd he h3 h4 h5
      obtain ⟨y, hy, _⟩ := exists_mem_not (S := piece S J a) (T := fun _ => false)
        (by rw [card_empty]; show 0 < card (fun y => J y && S (y + a)); omega)
      have hyJ := (piece_iff.1 hy).1
      have h6 : piece S J a (y + d) = false := by
        cases h7 : piece S J a (y + d)
        · rfl
        · exact (h3 y hy h7).elim
      have := (two_disj (C := J) (fun y hy => (piece_iff.1 hy).1) (h.sJ.add_right he) h4).2 h2 (y + d)
        (h.sJ.add _ _ hyJ hd) h6
      exact h5 y hy (by rw [← AbelianWalsh.add_assoc]; exact this)
    have R1 := rule a h1
    have R2 := rule b h1b
    have z : IsSub (fun x : V k => decide (x = 0)) := ⟨decide_eq_true rfl, fun x y hx hy => by
      rw [of_decide_eq_true hx, of_decide_eq_true hy]; exact decide_eq_true (AbelianWalsh.add_zero _)⟩
    have c1 := z.card_adj (v := d0) hd0'
    rw [card_zero] at c1
    obtain ⟨e0, he0, he0'⟩ := exists_mem_not (S := J) (T := adjoin (fun x => decide (x = 0)) d0) (by omega)
    have c2 := (z.adj d0).card_adj he0'
    obtain ⟨f0, hf0, hf0'⟩ := exists_mem_not (S := J)
      (T := adjoin (adjoin (fun x => decide (x = 0)) d0) e0) (by omega)
    have ne1 := adj_false he0'
    have ne2 := adj_false hf0'
    have ne3 := adj_false ne2.1
    have ne4 := adj_false ne2.2
    have z0 : ∀ {x y : V k}, decide (x + y = 0) = false → x + y ≠ 0 := fun h => of_decide_eq_false h
    have hu := hd0; have hv := he0; have hw := hf0
    have t : ∀ d, d ≠ 0 → J d = true → No (piece S J a) d ∨ No (piece S J b) d := n
    have huv := h.sJ.add _ _ hu hv
    have huw := h.sJ.add _ _ hu hw
    have hvw := h.sJ.add _ _ hv hw
    have nuv : d0 + e0 ≠ 0 := by rw [AbelianWalsh.add_comm]; exact z0 ne1.2
    have nuw : d0 + f0 ≠ 0 := by rw [AbelianWalsh.add_comm]; exact z0 ne3.2
    have nvw : e0 + f0 ≠ 0 := by rw [AbelianWalsh.add_comm]; exact z0 ne4.1
    have nuvw : d0 + e0 + f0 ≠ 0 := by
      rw [show d0 + e0 + f0 = f0 + e0 + d0 by simp only [ac]]; exact z0 ne4.2
    have tu := t d0 hd00 hu
    have tv := t e0 (of_decide_eq_false ne1.1) hv
    have tw := t f0 (of_decide_eq_false ne3.1) hw
    have tuv := t _ nuv huv
    have tuw := t _ nuw huw
    have tvw := t _ nvw hvw
    have tuvw := t _ nuvw (h.sJ.add _ _ huv hw)
    have c1' := two_colour (J := J) R1 R2 hu hv hw tw tuw tvw tuvw h.sJ tuv
    have c2' := two_colour (J := J) R2 R1 hu hv hw tw.symm tuw.symm tvw.symm tuvw.symm h.sJ tuv.symm
    have s1 : d0 + f0 + e0 = d0 + e0 + f0 := by simp only [ac]
    have s2 : e0 + f0 + d0 = d0 + e0 + f0 := by simp only [ac]
    have cm := @AbelianWalsh.add_comm k
    have d1' := two_colour (J := J) R1 R2 hu hw hv tv tuv (by rw [cm]; exact tvw) (by rw [s1]; exact tuvw)
      h.sJ tuw
    have d2' := two_colour (J := J) R2 R1 hu hw hv tv.symm tuv.symm (by rw [cm]; exact tvw.symm)
      (by rw [s1]; exact tuvw.symm) h.sJ tuw.symm
    have e1' := two_colour (J := J) R1 R2 hv hw hu tu (by rw [cm]; exact tuv) (by rw [cm]; exact tuw)
      (by rw [s2]; exact tuvw) h.sJ tvw
    have e2' := two_colour (J := J) R2 R1 hv hw hu tu.symm (by rw [cm]; exact tuv.symm)
      (by rw [cm]; exact tuw.symm) (by rw [s2]; exact tuvw.symm) h.sJ tvw.symm
    rcases tu with tu | tu <;> rcases tv with tv | tv
    · exact c1' tu tv
    · rcases tw with tw | tw
      · exact d1' tu tw
      · exact e2' tv tw
    · rcases tw with tw | tw
      · exact e1' tv tw
      · exact d2' tu tw
    · exact c2' tu tv
  · -- many points in `J + a`
    have h2 : ∀ d, d ≠ 0 → J d = true → No (fun y => J y && S (y + b)) d := fun d hd hdJ =>
      (n d hd hdJ).resolve_left (fun h3 => by have := half _ hdJ h3; omega)
    obtain hle | hgt := Nat.lt_or_ge (2 * card (fun y => J y && S (y + b))) (card J)
    · exact fin h.swap h2 (fun d hd hdJ => (m d hd hdJ).resolve_right (fun h5 => by
        have := half _ hdJ h5; omega))
    · have := h2 d0 hd00 hd0
      have h4 := uniq _ h2
      exfalso
      have : card (fun y => J y && S (y + b)) ≤ 1 := by
        obtain ⟨y0, h6, _⟩ := exists_mem_not (S := fun y => J y && S (y + b)) (T := fun _ => false)
          (by rw [card_empty]; omega)
        rw [Bool.and_eq_true] at h6
        rw [← card_zero k, ← card_translate (fun x => decide (x = 0)) y0]
        exact card_mono (fun y hy => by
          rw [Bool.and_eq_true] at hy
          exact decide_eq_true (add_eq_zero.2 (h4 y y0 hy.1 hy.2 h6.1 h6.2)))
      omega

end
end AbelianWalsh
