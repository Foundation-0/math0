import AbelianWalsh.Shape

/-
A nondegenerate subset of `F_2^k`, `k ≥ 6`, all of whose one-step projections (and those of its
complement) have an admissible shape, and which lies in a V-set, is a V-set.
-/

namespace AbelianWalsh

/-- Admissible shapes along every nonzero direction, no constant hyperplane and no period. -/
structure Good {k : Nat} (S : Subset k) : Prop where
  shape : ∀ c, c ≠ 0 → Shape c (fun y => S y || S (y + c))
  shape' : ∀ c, c ≠ 0 → Shape c (fun y => !S y || !S (y + c))
  hyp : ∀ l v e b, Lin l → l v = true → ∃ x, l x = e ∧ S x = b
  period : ∀ c, c ≠ 0 → ∃ x, S x ≠ S (x + c)

theorem Good.compl {k : Nat} {S : Subset k} (h : Good S) : Good (comp S) where
  shape := h.shape'
  shape' c hc := (h.shape c hc).congr (fun y => by unfold comp; rw [Bool.not_not, Bool.not_not])
  hyp l v e b hl hv := by
    obtain ⟨x, hx, hS⟩ := h.hyp l v e (!b) hl hv
    exact ⟨x, hx, by unfold comp; rw [hS, Bool.not_not]⟩
  period c hc := by
    obtain ⟨x, hx⟩ := h.period c hc
    exact ⟨x, fun e => hx (by unfold comp at e; exact Bool.not_inj e)⟩

theorem Good.translate {k : Nat} {S : Subset k} (h : Good S) (b : V k) : Good (fun x => S (x + b)) where
  shape c hc := ((h.shape c hc).translate b).congr (fun y => by
    rw [show y + c + b = y + b + c by simp only [ac]])
  shape' c hc := ((h.shape' c hc).translate b).congr (fun y => by
    rw [show y + c + b = y + b + c by simp only [ac]])
  hyp l v e d hl hv := by
    obtain ⟨x, hx, hS⟩ := h.hyp l v (e ^^ l b) d hl hv
    exact ⟨x + b, by rw [hl, hx]; cases e <;> cases l b <;> rfl, by rw [add_right_cancel', hS]⟩
  period c hc := by
    obtain ⟨x, hx⟩ := h.period c hc
    exact ⟨x + b, by
      rw [add_right_cancel', show x + b + c + b = x + c by simp only [ac]]; exact hx⟩

/-- The three possible shapes of `S ∩ (S + c)`. -/
theorem Good.inter {k : Nat} {S : Subset k} (h : Good S) {c : V k} (hc : c ≠ 0) :
    (∃ l v e, Lin l ∧ l v = true ∧ l c = false ∧ ∀ x, S x = true → S (x + c) = true → l x = e) ∨
    (∃ x A B, VP A B ∧ A c = true ∧ B c = true ∧ ∀ y, vset x A B y = (S y && S (y + c))) ∨
    (∃ x A B, VP A B ∧ A c = true ∧ B c = true ∧ ∀ y, vset x A B y = (!S y || !S (y + c))) := by
  cases h.shape' c hc with
  | flat l v e b hl hv h0 h1 =>
    cases b
    · obtain ⟨x, hx, hS⟩ := h.hyp l v e false hl hv
      have := h1 x hx
      rw [hS] at this; exact Bool.noConfusion this
    · refine Or.inl ⟨l, v, !e, hl, hv, h0, fun x hx hy => ?_⟩
      cases h2 : l x <;> cases e
      · have := h1 x h2; rw [hx, hy] at this; exact Bool.noConfusion this
      · rfl
      · rfl
      · have := h1 x h2; rw [hx, hy] at this; exact Bool.noConfusion this
  | pos x A B h1 ha hb e => exact Or.inr (Or.inr ⟨x, A, B, h1, ha, hb, e⟩)
  | neg x A B h1 ha hb e =>
    exact Or.inr (Or.inl ⟨x, A, B, h1, ha, hb, fun y => by rw [e]; cases S y <;> cases S (y + c) <;> rfl⟩)

/-- The three possible shapes of the complement of `S ∪ (S + c)`. -/
theorem Good.union {k : Nat} {S : Subset k} (h : Good S) {c : V k} (hc : c ≠ 0) :
    (∃ l v e, Lin l ∧ l v = true ∧ l c = false ∧ ∀ x, S x = false → S (x + c) = false → l x = e) ∨
    (∃ x A B, VP A B ∧ A c = true ∧ B c = true ∧ ∀ y, vset x A B y = (!S y && !S (y + c))) ∨
    (∃ x A B, VP A B ∧ A c = true ∧ B c = true ∧ ∀ y, vset x A B y = (S y || S (y + c))) := by
  rcases h.compl.inter hc with h1 | h1 | h1
  · obtain ⟨l, v, e, hl, hv, h0, h1⟩ := h1
    exact Or.inl ⟨l, v, e, hl, hv, h0, fun x hx hy => h1 x (by unfold comp; rw [hx]; rfl)
      (by unfold comp; rw [hy]; rfl)⟩
  · exact Or.inr (Or.inl h1)
  · obtain ⟨x, A, B, h0, ha, hb, e⟩ := h1
    exact Or.inr (Or.inr ⟨x, A, B, h0, ha, hb, fun y => by
      rw [e]; unfold comp; rw [Bool.not_not, Bool.not_not]⟩)

section
variable {k : Nat} {S A B : Subset k}

/-- When `S ∪ (S + c)` has fewer than half of the points it is a V-set. -/
theorem Good.small (h : Good S) {c : V k} (hc : c ≠ 0)
    (hs : 2 * card (fun y => S y || S (y + c)) < 2 ^ k) :
    ∃ x A B, VP A B ∧ A c = true ∧ B c = true ∧ ∀ y, vset x A B y = (S y || S (y + c)) := by
  have h2 := card_compl (fun y => S y || S (y + c))
  rcases h.union hc with ⟨l, v, e, hl, hv, _, h1⟩ | ⟨x, P, Q, h1, _, _, e⟩ | h1
  · have := card_hyp hl hv e
    have : card (fun y => !(S y || S (y + c))) ≤ card (fun y => l y == e) :=
      card_mono (fun y hy => by
        rw [Bool.not_eq_true', Bool.or_eq_false_iff] at hy
        rw [h1 y hy.1 hy.2]; exact beq_self_eq_true e)
    omega
  · have := h1.card_lt x
    rw [card_congr e] at this
    rw [card_congr (fun y => Bool.not_or (S y) (S (y + c)))] at h2
    omega
  · exact h1

/-- A smaller V-set contains `S`. -/
def Smaller (S A B : Subset k) : Prop :=
  ∃ t P Q, VP P Q ∧ (∀ y, S y = true → vset t P Q y = true) ∧ card (vset t P Q) < card (vset 0 A B)

theorem Smaller.symm (h : Smaller S B A) : Smaller S A B := by
  obtain ⟨t, P, Q, h1, h2, h3⟩ := h
  exact ⟨t, P, Q, h1, h2, by rwa [card_congr (vset_symm 0 A B)]⟩

/-- `S` lies in `A ∪ B` and meets every pair `{y, y + c}` in it, `c` in the centre. -/
structure Full (S A B : Subset k) : Prop where
  vp : VP A B
  sub : ∀ y, S y = true → A y = true ∨ B y = true
  pair : ∀ c, c ≠ 0 → A c = true → B c = true → ∀ y, A y = true ∨ B y = true →
    S y = true ∨ S (y + c) = true

theorem Full.symm (h : Full S A B) : Full S B A :=
  ⟨h.vp.symm, fun y hy => (h.sub y hy).symm, fun c hc ha hb y hy => h.pair c hc hb ha y hy.symm⟩

theorem not_mem_of (h : ∀ y, S y = true → A y = true ∨ B y = true) {y : V k} (ha : A y = false)
    (hb : B y = false) : S y = false := by
  cases hy : S y
  · rfl
  · rcases h y hy with h1 | h1
    · rw [ha] at h1; exact Bool.noConfusion h1
    · rw [hb] at h1; exact Bool.noConfusion h1

/-- `S` nondegenerate cannot have both colours in V-sets. -/
theorem no_both (h : VP A B) (hin : ∀ y, S y = true → A y = true ∨ B y = true) {x : V k}
    {P Q : Subset k} (h' : VP P Q) (hT : ∀ y, S y = false → vset x P Q y = true) : False := by
  have h1 := h.card_lt 0
  have h2 := h'.card_lt x
  have h3 := card_compl S
  have h4 : card S ≤ card (vset 0 A B) := card_mono (fun y hy => by
    rw [vset_iff, AbelianWalsh.add_zero]; exact hin y hy)
  have h5 : card (fun y => !S y) ≤ card (vset x P Q) := card_mono (fun y hy => hT y (by
    rwa [Bool.not_eq_true'] at hy))
  omega

/-- The projection along `c`, a point of `A` outside the centre. -/
theorem Full.side (h : Full S A B) (hS : Good S) (hB : 8 * card B ≤ 2 ^ k) {c : V k} (hcA : A c = true)
    (hcB : B c = false) :
    ∃ t P Q, VP P Q ∧ P c = true ∧ Q c = true ∧ (∀ x, P x = true → A x = true) ∧
      (∀ x, Q x = true → B x = true ∨ B (x + c) = true) ∧ A t = true ∧ B t = true ∧
      ∀ y, (P (y + t) = true ∨ Q (y + t) = true) ↔ (S y = true ∨ S (y + c) = true) := by
  have hc0 : c ≠ 0 := by rintro rfl; rw [h.vp.sb.zero] at hcB; exact Bool.noConfusion hcB
  have hBc := h.vp.sb.card_adj hcB
  have hbig : VP A (adjoin B c) := ⟨h.vp.sa, h.vp.sb.adj c, h.vp.ca, by omega, fun x => by
    obtain ⟨a, b, ha, hb, e⟩ := h.vp.span x
    exact ⟨a, b, ha, adj_of_mem hb, e⟩⟩
  have hin : ∀ y, (S y || S (y + c)) = true → A y = true ∨ adjoin B c y = true := by
    intro y hy
    rw [Bool.or_eq_true] at hy
    rcases hy with hy | hy
    · exact (h.sub y hy).imp_right adj_of_mem
    · rcases h.sub _ hy with h1 | h1
      · rw [h.vp.sa.add_right hcA] at h1; exact Or.inl h1
      · exact Or.inr (by unfold adjoin; rw [h1, Bool.or_true])
  obtain ⟨t, P, Q, hPQ, hPc, hQc, e⟩ := hS.small hc0 (by
    refine Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 (card_mono (T := vset 0 A (adjoin B c)) ?_))
      (hbig.card_lt 0)
    intro y hy
    rw [vset_iff, AbelianWalsh.add_zero]; exact hin y hy)
  obtain ⟨htA, htB, P', Q', h1, h2, h3, h4, h5⟩ := hPQ.contained hbig (fun y hy => hin y (by
    rw [← e]; exact hy))
  obtain ⟨hPc', hQc'⟩ := h5 c hPc hQc
  have fin : ∀ y, (P' (y + t) = true ∨ Q' (y + t) = true) ↔ (S y = true ∨ S (y + c) = true) := by
    intro y; rw [← vset_iff, ← h2, e, Bool.or_eq_true]
  rcases adj_cases htB with h6 | h6
  · exact ⟨t, P', Q', h1, hPc', hQc', h3, fun x hx => adj_cases (h4 x hx), htA, h6, fin⟩
  · refine ⟨t + c, P', Q', h1, hPc', hQc', h3, fun x hx => adj_cases (h4 x hx),
      by rw [h.vp.sa.add_right hcA]; exact htA, h6, fun y => ?_⟩
    rw [← fin, ← AbelianWalsh.add_assoc, h1.sa.add_right hPc', h1.sb.add_right hQc']

/-- Either the large side of `B` is full, or a smaller V-set contains `S`. -/
theorem Full.fill (h : Full S A B) (hS : Good S) (hB : 8 * card B ≤ 2 ^ k) {d : V k} (hd : d ≠ 0)
    (hdA : A d = true) (hdB : B d = true) :
    Smaller S A B ∨ ∀ y, B y = true → A y = false → S y = true := by
  by_cases h0 : ∀ y, B y = true → A y = false → S y = true
  · exact Or.inr h0
  · refine Or.inl ?_
    obtain ⟨b, hbB, hbA, hbS⟩ : ∃ y, B y = true ∧ A y = false ∧ S y = false := by
      by_cases h1 : ∃ y, B y = true ∧ A y = false ∧ S y = false
      · exact h1
      · exact (h0 (fun y h2 h3 => by
          cases h4 : S y
          · exact (h1 ⟨y, h2, h3, h4⟩).elim
          · rfl)).elim
    obtain ⟨c, hcA, hcB⟩ := h.vp.exists_left'
    obtain ⟨t, P, Q, hPQ, hPc, hQc, hPA, hQB, htA, htB, e⟩ := h.side hS hB hcA hcB
    -- on `B` outside the centre, membership is governed by `Q`
    have key : ∀ y, B y = true → A y = false → (Q (y + t) = true ↔ S y = true) := by
      intro y hyB hyA
      constructor
      · intro hq
        refine ((e y).1 (Or.inr hq)).resolve_right (fun h2 => ?_)
        rw [not_mem_of h.sub (by rw [h.vp.sa.add_right hcA, hyA])
          (by rw [h.vp.sb.add_left hyB, hcB])] at h2
        exact Bool.noConfusion h2
      · intro hs
        refine ((e y).2 (Or.inl hs)).resolve_left (fun h2 => ?_)
        have := hPA _ h2
        rw [h.vp.sa.add_right htA, hyA] at this; exact Bool.noConfusion this
    refine ⟨t, A, fun x => Q x && B x, ⟨h.vp.sa, hPQ.sb.inter h.vp.sb, h.vp.ca, ?_, ?_⟩, ?_, ?_⟩
    · have : card (fun x => Q x && B x) ≤ card B := card_mono (fun x hx => (Bool.and_eq_true _ _ ▸ hx).2)
      have := h.vp.cb; omega
    · intro x
      obtain ⟨a, b, ha, hb, rfl⟩ := h.vp.span x
      cases hbA' : A b
      · rcases h.pair d hd hdA hdB b (Or.inr hb) with h2 | h2
        · refine ⟨a + t, b + t, h.vp.sa.add _ _ ha htA, ?_, by simp only [ac]⟩
          rw [(key b hb hbA').2 h2, h.vp.sb.add _ _ hb htB]; rfl
        · refine ⟨a + d + t, b + d + t, h.vp.sa.add _ _ (h.vp.sa.add _ _ ha hdA) htA, ?_,
            by simp only [ac]⟩
          rw [(key (b + d) (h.vp.sb.add _ _ hb hdB) (by rw [h.vp.sa.add_right hdA, hbA'])).2 h2,
            h.vp.sb.add _ _ (h.vp.sb.add _ _ hb hdB) htB]; rfl
      · exact ⟨a + b, 0, h.vp.sa.add _ _ ha hbA', (hPQ.sb.inter h.vp.sb).zero, (AbelianWalsh.add_zero _).symm⟩
    · intro y hy
      rw [vset_iff]
      cases hyA : A y
      · have hyB := (h.sub y hy).resolve_left (by rw [hyA]; exact Bool.false_ne_true)
        exact Or.inr (by rw [(key y hyB hyA).2 hy, h.vp.sb.add _ _ hyB htB]; rfl)
      · exact Or.inl (h.vp.sa.add _ _ hyA htA)
    · refine card_lt (y := b) (fun x hx => ?_) ?_ ?_
      · rw [vset_iff, AbelianWalsh.add_zero]
        rcases vset_iff.1 hx with h2 | h2
        · exact Or.inl (by rwa [h.vp.sa.add_right htA] at h2)
        · exact Or.inr (by rw [Bool.and_eq_true, h.vp.sb.add_right htB] at h2; exact h2.2)
      · rw [vset_iff, AbelianWalsh.add_zero]; exact Or.inr hbB
      · have h2 : Q (b + t) = false := by
          cases h2 : Q (b + t)
          · rfl
          · rw [(key b hbB hbA).1 h2] at hbS; exact Bool.noConfusion hbS
        show (A (b + t) || (Q (b + t) && B (b + t))) = false
        rw [h.vp.sa.add_right htA, hbA, h2]; rfl

/-- On `A` outside the centre and its translate by `c`, membership in the projection is given by `P`. -/
theorem side_iff {t c : V k} {P Q : Subset k} (hB : IsSub B)
    (hQB : ∀ x, Q x = true → B x = true ∨ B (x + c) = true) (htB : B t = true)
    (e : ∀ y, (P (y + t) = true ∨ Q (y + t) = true) ↔ (S y = true ∨ S (y + c) = true)) {y : V k}
    (hy : B y = false) (hyc : B (y + c) = false) :
    P (y + t) = true ↔ (S y = true ∨ S (y + c) = true) := by
  rw [← e]
  refine ⟨Or.inl, fun h => h.resolve_right (fun h2 => ?_)⟩
  rcases hQB _ h2 with h3 | h3
  · rw [hB.add_right htB, hy] at h3; exact Bool.noConfusion h3
  · rw [show y + t + c = y + c + t by simp only [ac], hB.add_right htB, hyc] at h3
    exact Bool.noConfusion h3

/-- Either all points of `A` outside the centre missing from `S` lie in one coset of the centre, or a
smaller V-set contains `S`. -/
theorem Full.coset (h : Full S A B) (hS : Good S) (hB : 8 * card B ≤ 2 ^ k) {d : V k}
    (hd : d ≠ 0) (hdA : A d = true) (hdB : B d = true) :
    Smaller S A B ∨ ∀ s s', A s = true → B s = false → S s = false → A s' = true → B s' = false →
      S s' = false → B (s + s') = true := by
  -- the good case: the centre lies in every `P`
  by_cases hgood : ∀ c, A c = true → B c = false → ∀ y, A y = true → B y = false →
      B (y + c) = false → S y = true ∨ S (y + c) = true
  · refine Or.inr (fun s s' h1 h2 h3 h4 h5 h6 => ?_)
    cases h7 : B (s + s')
    · have := hgood (s + s') (h.vp.sa.add _ _ h1 h4) h7 s h1 h2 (by rw [add_cancel, h5])
      rw [add_cancel, h3, h6] at this
      exact this.elim (fun h => Bool.noConfusion h) (fun h => Bool.noConfusion h)
    · rfl
  refine Or.inl ?_
  obtain ⟨c, hcA, hcB, y0, h1, h2, h3, h4, h5⟩ : ∃ c, A c = true ∧ B c = false ∧ ∃ y, A y = true ∧
      B y = false ∧ B (y + c) = false ∧ S y = false ∧ S (y + c) = false := by
    by_cases hx : ∃ c, A c = true ∧ B c = false ∧ ∃ y, A y = true ∧
      B y = false ∧ B (y + c) = false ∧ S y = false ∧ S (y + c) = false
    · exact hx
    · refine (hgood (fun c a1 a2 y a3 a4 a5 => ?_)).elim
      cases a6 : S y
      · cases a7 : S (y + c)
        · exact (hx ⟨c, a1, a2, y, a3, a4, a5, a6, a7⟩).elim
        · exact Or.inr rfl
      · exact Or.inl rfl
  obtain ⟨t, P, Q, hPQ, hPc, hQc, hPA, hQB, htA, htB, e⟩ := h.side hS hB hcA hcB
  have key := fun {y} => side_iff (y := y) h.vp.sb hQB htB e
  -- translates by centre points
  have shift : ∀ {d y}, d ≠ 0 → A d = true → B d = true → A y = true → B y = false →
      B (y + c) = false → P (y + t) = false → P (y + d + t) = true := by
    intro d y hd hdA hdB hy h6 h7 h8
    rw [key (by rw [h.vp.sb.add_right hdB, h6])
      (by rw [show y + d + c = y + c + d by simp only [ac], h.vp.sb.add_right hdB, h7])]
    rcases h.pair d hd hdA hdB y (Or.inl hy) with h9 | h9
    · rw [(key h6 h7).2 (Or.inl h9)] at h8; exact Bool.noConfusion h8
    · exact Or.inl h9
  have hy0 : P (y0 + t) = false := by
    cases h6 : P (y0 + t)
    · rfl
    · have := (key h2 h3).1 h6
      rw [h4, h5] at this
      exact this.elim (fun h => Bool.noConfusion h) (fun h => Bool.noConfusion h)
  -- so the centre is `{0, d}`
  have cent : ∀ d', A d' = true → B d' = true → d' = 0 ∨ d' = d := by
    intro d' h6 h7
    by_cases h8 : d' = 0
    · exact Or.inl h8
    by_cases h9 : d' = d
    · exact Or.inr h9
    exfalso
    have a1 := shift hd hdA hdB h1 h2 h3 hy0
    have a2 := shift h8 h6 h7 h1 h2 h3 hy0
    have a3 := shift (add_ne_zero h9) (h.vp.sa.add _ _ h6 hdA) (h.vp.sb.add _ _ h7 hdB) h1 h2 h3 hy0
    have := hPQ.sa.add _ _ (hPQ.sa.add _ _ a1 a2) a3
    rw [show y0 + d + t + (y0 + d' + t) + (y0 + (d' + d) + t) = y0 + t by simp only [ac], hy0] at this
    exact Bool.noConfusion this
  have hPd : P d = false := by
    cases h6 : P d
    · rfl
    · have := shift hd hdA hdB h1 h2 h3 hy0
      rw [show y0 + d + t = y0 + t + d by simp only [ac], hPQ.sa.add_right h6, hy0] at this
      exact Bool.noConfusion this
  -- the two halves of `A`
  have half : ∀ {y}, A y = true → B y = false → B (y + c) = false →
      (P (y + t) = true ↔ S y = true) := by
    intro y h6 h7 h8
    refine ⟨fun h9 => ?_, fun h9 => (key h7 h8).2 (Or.inl h9)⟩
    rcases h.pair d hd hdA hdB y (Or.inl h6) with h10 | h10
    · exact h10
    · have := (key (y := y + d) (by rw [h.vp.sb.add_right hdB, h7])
        (by rw [show y + d + c = y + c + d by simp only [ac], h.vp.sb.add_right hdB, h8])).2 (Or.inl h10)
      rw [show y + d + t = y + t + d by simp only [ac], hPQ.sa.add_left h9, hPd] at this
      exact Bool.noConfusion this
  -- sizes: the axis `A` has at least 16 points
  have hD : card (fun x => A x && B x) = 2 := by
    have h6 : card (fun x => A x && B x) = card (adjoin (fun x : V k => decide (x = 0)) d) :=
      card_congr (fun x => by
        unfold adjoin
        cases h7 : (decide (x = 0) || decide (x + d = 0))
        · rw [Bool.or_eq_false_iff] at h7
          cases h8 : (A x && B x)
          · rfl
          · rw [Bool.and_eq_true] at h8
            rcases cent x h8.1 h8.2 with h9 | h9
            · exact (of_decide_eq_false h7.1 h9).elim
            · exact (of_decide_eq_false h7.2 (by rw [h9, AbelianWalsh.add_self])).elim
        · rw [Bool.or_eq_true, decide_eq_true_iff, decide_eq_true_iff, add_eq_zero] at h7
          rcases h7 with h7 | h7
          · rw [h7, h.vp.sa.zero, h.vp.sb.zero]; rfl
          · rw [h7, hdA, hdB]; rfl)
    have z : IsSub (fun x : V k => decide (x = 0)) := ⟨decide_eq_true rfl, fun x y hx hy => by
      rw [of_decide_eq_true hx, of_decide_eq_true hy]; exact decide_eq_true (AbelianWalsh.add_zero _)⟩
    rw [h6, z.card_adj (decide_eq_false hd)]
    rw [card_zero]
  have hA16 : 16 ≤ card A := by
    have h6 := card_mul h.vp.sa h.vp.sb (IsSub.univ k) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun x _ => h.vp.span x)
    rw [card_univ, hD] at h6
    have h7 : card A * (8 * card B) ≤ card A * 2 ^ k := Nat.mul_le_mul_left _ hB
    rw [Nat.mul_left_comm, h6] at h7
    have h8 : 2 ^ k * 16 ≤ 2 ^ k * card A := by rw [Nat.mul_comm _ (card A)]; omega
    exact Nat.le_of_mul_le_mul_left h8 (Nat.two_pow_pos k)
  -- the extra point is absent
  have ext : S (c + t + d) = false := by
    cases h6 : S (c + t + d)
    · rfl
    exfalso
    -- a point `c2` of `P` outside the centre and its translate by `c`
    have s1 : IsSub (fun x => A x && B x) := h.vp.sa.inter h.vp.sb
    have c1 : card (adjoin (fun x => A x && B x) c) = 4 := by
      rw [s1.card_adj (by rw [hcA, hcB]; rfl), hD]
    obtain ⟨u, hu, hu'⟩ := exists_mem_not (S := A) (T := adjoin (fun x => A x && B x) c) (by omega)
    have out : ∀ {u}, A u = true → adjoin (fun x => A x && B x) c u = false →
        B u = false ∧ B (u + c) = false := by
      intro u hu hu'
      have := adj_false hu'
      rw [h.vp.sa.add_right hcA, hu, Bool.true_and, Bool.true_and] at this
      exact this
    obtain ⟨c2, hc2, hc2P, hc2B, hc2c⟩ : ∃ c2, A c2 = true ∧ P c2 = true ∧ B c2 = false ∧
        B (c2 + c) = false := by
      have a1 := out hu hu'
      cases a2 : P u
      · refine ⟨u + d, h.vp.sa.add _ _ hu hdA, ?_, by rw [h.vp.sb.add_right hdB, a1.1],
          by rw [show u + d + c = u + c + d by simp only [ac], h.vp.sb.add_right hdB, a1.2]⟩
        have := shift (y := u + t) hd hdA hdB (h.vp.sa.add _ _ hu htA)
          (by rw [h.vp.sb.add_right htB, a1.1])
          (by rw [show u + t + c = u + c + t by simp only [ac], h.vp.sb.add_right htB, a1.2])
          (by rw [add_right_cancel', a2])
        rwa [show u + t + d + t = u + d by simp only [ac]] at this
      · exact ⟨u, hu, a2, a1.1, a1.2⟩
    have c2' := card_adjoin_le (adjoin (fun x => A x && B x) c) c2
    obtain ⟨w, hw, hw'⟩ := exists_mem_not (S := A)
      (T := adjoin (adjoin (fun x => A x && B x) c) c2) (by omega)
    have w1 := adj_false hw'
    have w2 := out hw w1.1
    have w3 := out (h.vp.sa.add _ _ hw hc2) w1.2
    obtain ⟨t2, P2, Q2, hPQ2, hP2c, _, _, hQB2, htA2, htB2, e2⟩ := h.side hS hB hc2 hc2B
    have key2 := fun {y} => side_iff (y := y) h.vp.sb hQB2 htB2 e2
    -- `d` lies in `P2`
    have z1 : S (c + c2 + t) = true := by
      refine (half (h.vp.sa.add _ _ (h.vp.sa.add _ _ hcA hc2) htA)
        (by rw [h.vp.sb.add_right htB, AbelianWalsh.add_comm, hc2c])
        (by rw [show c + c2 + t + c = c2 + t by simp only [ac], h.vp.sb.add_right htB, hc2B])).1 ?_
      rw [add_right_cancel']; exact hPQ.sa.add _ _ hPc hc2P
    have z2 : P2 (c + t + d + t2) = true :=
      (key2 (by rw [h.vp.sb.add_right hdB, h.vp.sb.add_right htB, hcB])
        (by rw [show c + t + d + c2 = c2 + c + (t + d) by simp only [ac],
          h.vp.sb.add_right (h.vp.sb.add _ _ htB hdB), hc2c])).2 (Or.inl h6)
    have z3 : P2 (c + c2 + t + t2) = true :=
      (key2 (by rw [h.vp.sb.add_right htB, AbelianWalsh.add_comm, hc2c])
        (by rw [show c + c2 + t + c2 = c + t by simp only [ac], h.vp.sb.add_right htB, hcB])).2 (Or.inl z1)
    have z4 : P2 d = true := by
      have := hPQ2.sa.add _ _ (hPQ2.sa.add _ _ z2 z3) hP2c
      rwa [show c + t + d + t2 + (c + c2 + t + t2) + c2 = d by simp only [ac]] at this
    -- but `d` changes membership at `w`
    have flip : ∀ {y}, A y = true → B y = false → B (y + c) = false → B (y + c2) = false →
        B (y + c2 + c) = false → (P2 (y + t2) = true ↔ P (y + t) = true) := by
      intro y y1 y2 y3 y4 y5
      rw [key2 y2 y4, ← half y1 y2 y3, ← half (h.vp.sa.add _ _ y1 hc2) y4 y5,
        show y + c2 + t = y + t + c2 by simp only [ac], hPQ.sa.add_right hc2P, or_self]
    have f1 := flip hw w2.1 w2.2 w3.1 w3.2
    have f2 := flip (y := w + d) (h.vp.sa.add _ _ hw hdA) (by rw [h.vp.sb.add_right hdB, w2.1])
      (by rw [show w + d + c = w + c + d by simp only [ac], h.vp.sb.add_right hdB, w2.2])
      (by rw [show w + d + c2 = w + c2 + d by simp only [ac], h.vp.sb.add_right hdB, w3.1])
      (by rw [show w + d + c2 + c = w + c2 + c + d by simp only [ac], h.vp.sb.add_right hdB, w3.2])
    rw [show w + d + t2 = w + t2 + d by simp only [ac], hPQ2.sa.add_right z4, f1] at f2
    cases f3 : P (w + t)
    · have := shift hd hdA hdB hw w2.1 w2.2 f3
      rw [f2.2 this] at f3; exact Bool.noConfusion f3
    · have := f2.1 f3
      rw [show w + d + t = w + t + d by simp only [ac], hPQ.sa.add_left f3, hPd] at this
      exact Bool.noConfusion this
  -- the smaller V-set
  have cover : ∀ x, A x = true → P x = true ∨ P (x + d) = true := by
    -- `P` has index two in `A`
    have big : ∀ x, A x = true → B x = false → B (x + c) = false → P x = true ∨ P (x + d) = true := by
      intro x a1 a2 a3
      cases a4 : P x
      · have := shift (y := x + t) hd hdA hdB (h.vp.sa.add _ _ a1 htA)
          (by rw [h.vp.sb.add_right htB, a2])
          (by rw [show x + t + c = x + c + t by simp only [ac], h.vp.sb.add_right htB, a3])
          (by rw [add_right_cancel', a4])
        rw [show x + t + d + t = x + d by simp only [ac]] at this
        exact Or.inr this
      · exact Or.inl rfl
    intro x a1
    cases a2 : B x
    · cases a3 : B (x + c)
      · exact big x a1 a2 a3
      · rcases cent _ (h.vp.sa.add _ _ a1 hcA) a3 with a4 | a4
        · rw [add_eq_zero.1 a4]; exact Or.inl hPc
        · refine Or.inr ?_
          rw [← a4, add_cancel]; exact hPc
    · rcases cent x a1 a2 with a3 | a3
      · rw [a3]; exact Or.inl hPQ.sa.zero
      · rw [a3, AbelianWalsh.add_self]; exact Or.inr hPQ.sa.zero
  refine ⟨t, P, B, ⟨hPQ.sa, h.vp.sb, hPQ.ca, h.vp.cb, fun x => ?_⟩, fun y hy => ?_, ?_⟩
  · obtain ⟨a, b, ha, hb, rfl⟩ := h.vp.span x
    rcases cover a ha with h6 | h6
    · exact ⟨a, b, h6, hb, rfl⟩
    · exact ⟨a + d, b + d, h6, h.vp.sb.add _ _ hb hdB, by simp only [ac]⟩
  · rw [vset_iff, h.vp.sb.add_right htB]
    cases h6 : B y
    · refine Or.inl ?_
      have h7 := (h.sub y hy).resolve_right (by rw [h6]; exact Bool.false_ne_true)
      cases h8 : B (y + c)
      · exact (half h7 h6 h8).2 hy
      · have h9 : B (y + c + t) = true := h.vp.sb.add _ _ h8 htB
        rcases cent _ (h.vp.sa.add _ _ (h.vp.sa.add _ _ h7 hcA) htA) h9 with h10 | h10
        · have : y + t = c := by rw [← add_eq_zero, ← h10]; simp only [ac]
          rw [this]; exact hPc
        · have : y = c + t + d := by rw [← h10]; simp only [ac]
          rw [this, ext] at hy; exact Bool.noConfusion hy
    · exact Or.inr rfl
  · refine card_lt (y := c + d + t) (fun x hx => ?_) ?_ ?_
    · rw [vset_iff, AbelianWalsh.add_zero]
      rcases vset_iff.1 hx with h2 | h2
      · exact Or.inl (by have := hPA _ h2; rwa [h.vp.sa.add_right htA] at this)
      · exact Or.inr (by rwa [h.vp.sb.add_right htB] at h2)
    · rw [vset_iff, AbelianWalsh.add_zero]
      exact Or.inl (h.vp.sa.add _ _ (h.vp.sa.add _ _ hcA hdA) htA)
    · unfold vset
      rw [add_right_cancel', hPQ.sa.add_left hPc, hPd, h.vp.sb.add_right hdB, hcB]; rfl

/-- With one side full and at most one coset missing from the other, `S` would have a period. -/
theorem Full.contra (h : Full S A B) (hS : Good S) {d : V k} (hd : d ≠ 0) (hdA : A d = true)
    (hdB : B d = true) (hfill : ∀ y, B y = true → A y = false → S y = true)
    (hco : ∀ s s', A s = true → B s = false → S s = false → A s' = true → B s' = false →
      S s' = false → B (s + s') = true) : False := by
  -- every point of `A` outside the centre is good, or the sum of two good ones
  have good2 : ∀ a, A a = true → B a = false → (∀ e, A e = true → B e = true → S (a + e) = true) ∨
      ∃ a', A a' = true ∧ B a' = false ∧ B (a + a') = false ∧
        (∀ e, A e = true → B e = true → S (a' + e) = true) ∧
        ∀ e, A e = true → B e = true → S (a + a' + e) = true := by
    intro a h1 h2
    by_cases h3 : ∀ e, A e = true → B e = true → S (a + e) = true
    · exact Or.inl h3
    refine Or.inr ?_
    obtain ⟨e, he, he', hs⟩ : ∃ e, A e = true ∧ B e = true ∧ S (a + e) = false := by
      by_cases h4 : ∃ e, A e = true ∧ B e = true ∧ S (a + e) = false
      · exact h4
      · exact (h3 (fun e h5 h6 => by
          cases h7 : S (a + e)
          · exact (h4 ⟨e, h5, h6, h7⟩).elim
          · rfl)).elim
    have ok : ∀ {x}, A x = true → B x = false → B (a + x) = false →
        ∀ e, A e = true → B e = true → S (x + e) = true := by
      intro x h4 h5 h6 e' h7 h8
      cases h9 : S (x + e')
      · have := hco (a + e) (x + e') (h.vp.sa.add _ _ h1 he) (by rw [h.vp.sb.add_right he', h2]) hs
          (h.vp.sa.add _ _ h4 h7) (by rw [h.vp.sb.add_right h8, h5]) h9
        rw [show a + e + (x + e') = a + x + (e + e') by simp only [ac],
          h.vp.sb.add_right (h.vp.sb.add _ _ he' h8), h6] at this
        exact Bool.noConfusion this
      · rfl
    obtain ⟨u, v, hu, hv, hu', hv', huv⟩ := h.vp.two_left
    have fin : ∀ {x}, A x = true → B x = false → B (a + x) = false → ∃ a', A a' = true ∧ B a' = false ∧
        B (a + a') = false ∧ (∀ e, A e = true → B e = true → S (a' + e) = true) ∧
        ∀ e, A e = true → B e = true → S (a + a' + e) = true := fun {x} h4 h5 h6 =>
      ⟨x, h4, h5, h6, ok h4 h5 h6, ok (h.vp.sa.add _ _ h1 h4) h6 (by rw [add_cancel, h5])⟩
    cases h4 : B (a + u)
    · exact fin hu hu' h4
    · refine fin hv hv' ?_
      cases h5 : B (a + v)
      · rfl
      · rw [h.vp.sb.diff (by rw [AbelianWalsh.add_comm]; exact h4)
          (by rw [AbelianWalsh.add_comm]; exact h5)] at huv
        exact Bool.noConfusion huv
  rcases hS.inter hd with ⟨l, v, e, hl, hv, hld, h1⟩ | ⟨x, P, Q, hPQ, hPd, hQd, h1⟩ |
    ⟨x, P, Q, hPQ, _, _, h1⟩
  · -- a hyperplane
    have onB : ∀ b, B b = true → A b = false → l b = e := fun b h2 h3 =>
      h1 b (hfill b h2 h3) (hfill _ (h.vp.sb.add _ _ h2 hdB) (by rw [h.vp.sa.add_right hdA, h3]))
    obtain ⟨u, w, hu, hw, hu', hw', huw⟩ := h.vp.symm.two_left
    have e0 : e = false := by
      have h2 := onB _ (h.vp.sb.add _ _ hu hw) huw
      rw [hl, onB u hu hu', onB w hw hw', Bool.xor_self] at h2; exact h2.symm
    subst e0
    have onD : ∀ x, A x = true → B x = true → l x = false := by
      intro x h2 h3
      have h4 := onB _ (h.vp.sb.add _ _ hu h3) (by rw [h.vp.sa.add_right h2, hu'])
      rw [hl, onB u hu hu', Bool.false_xor] at h4; exact h4
    have good0 : ∀ a, (∀ e, A e = true → B e = true → S (a + e) = true) → l a = false := fun a h2 => by
      refine h1 a ?_ (h2 d hdA hdB)
      have := h2 0 h.vp.sa.zero h.vp.sb.zero
      rwa [AbelianWalsh.add_zero] at this
    have onA : ∀ a, A a = true → l a = false := by
      intro a h2
      cases h3 : B a
      · rcases good2 a h2 h3 with h4 | ⟨a', _, _, _, h4, h5⟩
        · exact good0 a h4
        · have := good0 _ h5
          rwa [hl, good0 _ h4, Bool.xor_false] at this
      · exact onD a h2 h3
    obtain ⟨a, b, ha, hb, rfl⟩ := h.vp.span v
    have hlb : l b = false := by
      cases h3 : A b
      · exact onB b hb h3
      · exact onD b h3 hb
    rw [hl, onA a ha, hlb] at hv; exact Bool.noConfusion hv
  · -- a V-set
    obtain ⟨hxA, hxB, P', Q', h2, h3, h4, h5, _⟩ := hPQ.contained h.vp (fun y hy => by
      rw [h1, Bool.and_eq_true] at hy; exact h.sub y hy.1)
    have mem : ∀ y, S y = true → S (y + d) = true → P' (y + x) = true ∨ Q' (y + x) = true := by
      intro y h6 h7
      rw [← vset_iff, ← h3, h1, h6, h7]; rfl
    have onB : ∀ b, B b = true → A b = false → Q' (b + x) = true := fun b h6 h7 =>
      (mem b (hfill b h6 h7) (hfill _ (h.vp.sb.add _ _ h6 hdB) (by rw [h.vp.sa.add_right hdA, h7]))).resolve_left
        (fun h8 => by have := h4 _ h8; rw [h.vp.sa.add_right hxA, h7] at this; exact Bool.noConfusion this)
    obtain ⟨u, _, hu, _, hu', _⟩ := h.vp.symm.two_left
    have DQ : ∀ e, A e = true → B e = true → Q' e = true := by
      intro e h6 h7
      have h8 := h2.sb.add _ _ (onB u hu hu')
        (onB _ (h.vp.sb.add _ _ hu h7) (by rw [h.vp.sa.add_right h6, hu']))
      rwa [show u + x + (u + e + x) = e by simp only [ac]] at h8
    have goodA : ∀ a, A a = true → B a = false → (∀ e, A e = true → B e = true → S (a + e) = true) →
        (∀ e, A e = true → B e = true → P' e = true) ∧ P' a = true := by
      intro a h6 h7 h8
      have h9 : ∀ e, A e = true → B e = true → P' (a + e + x) = true := fun e h10 h11 =>
        (mem _ (h8 e h10 h11) (by
          rw [AbelianWalsh.add_assoc]; exact h8 _ (h.vp.sa.add _ _ h10 hdA) (h.vp.sb.add _ _ h11 hdB))).resolve_right
          (fun h12 => by
            have := h5 _ h12
            rw [h.vp.sb.add_right hxB, h.vp.sb.add_right h11, h7] at this; exact Bool.noConfusion this)
      have h10 : ∀ e, A e = true → B e = true → P' e = true := fun e h11 h12 => by
        have := h2.sa.add _ _ (h9 _ h11 h12) (h9 0 h.vp.sa.zero h.vp.sb.zero)
        rwa [AbelianWalsh.add_zero, show a + e + x + (a + x) = e by simp only [ac]] at this
      refine ⟨h10, ?_⟩
      have := h9 _ hxA hxB
      rwa [add_right_cancel'] at this
    obtain ⟨u', _, hu1, _, hu2, _⟩ := h.vp.two_left
    have DP : ∀ e, A e = true → B e = true → P' e = true := by
      rcases good2 u' hu1 hu2 with h6 | ⟨a', h7, h8, _, h9, _⟩
      · exact (goodA u' hu1 hu2 h6).1
      · exact (goodA a' h7 h8 h9).1
    have allA : ∀ a, A a = true → P' a = true := by
      intro a h6
      cases h7 : B a
      · rcases good2 a h6 h7 with h8 | ⟨a', h8, h9, h10, h11, h12⟩
        · exact (goodA a h6 h7 h8).2
        · have := h2.sa.add _ _ (goodA _ (h.vp.sa.add _ _ h6 h8) h10 h12).2 (goodA a' h8 h9 h11).2
          rwa [add_right_cancel'] at this
      · exact DP a h6 h7
    have full : ∀ y, S y = true ↔ (A y = true ∨ B y = true) := by
      intro y
      refine ⟨h.sub y, fun h6 => ?_⟩
      cases h7 : A y
      · exact hfill y (h6.resolve_left (by rw [h7]; exact Bool.false_ne_true)) h7
      · have : vset x P' Q' y = true := vset_iff.2 (Or.inl (allA _ (h.vp.sa.add _ _ h7 hxA)))
        rw [← h3, h1, Bool.and_eq_true] at this; exact this.1
    obtain ⟨y, hy⟩ := hS.period d hd
    refine hy (Bool.eq_iff_iff.2 ?_)
    rw [full, full, h.vp.sa.add_right hdA, h.vp.sb.add_right hdB]
  · exact no_both h.vp h.sub hPQ (fun y hy => by rw [h1, hy]; rfl)

/-- When `B` has codimension two and the centre at least four points, `B` is full outside `A`. -/
theorem Full.fillQuarter (h : Full S A B) (hS : Good S) (hB : 4 * card B = 2 ^ k)
    (hA : 4 * card A = 2 ^ k) {d d' : V k}
    (hd : d ≠ 0) (hdA : A d = true) (hdB : B d = true) (hd' : d' ≠ 0) (hdA' : A d' = true)
    (hdB' : B d' = true) (hdd : d ≠ d') : ∀ y, B y = true → A y = false → S y = true := by
  have hN := Nat.two_pow_pos k
  obtain ⟨c, hcA, hcB⟩ := h.vp.exists_left'
  have hc0 : c ≠ 0 := by rintro rfl; rw [h.vp.sb.zero] at hcB; exact Bool.noConfusion hcB
  have hH := h.vp.sb.adj c
  have cH := h.vp.sb.card_adj hcB
  have hl := lin_of_big hH (by omega)
  obtain ⟨w, hw⟩ := exists_not_mem (T := adjoin B c) (by omega)
  obtain ⟨v, hv, hvH⟩ := h.vp.exists_left hH (fun x hx => adj_of_mem hx) hw
  have hlv : (fun x => !adjoin B c x) v = true := by show (!adjoin B c v) = true; rw [hvH]; rfl
  -- outside `H` and `A` there is no point of the projection
  have o1 := card_half hl hlv h.vp.sa hv 0 true
  have o2 := card_hyp hl hlv true
  have o3 := card_split (fun y => (!adjoin B c y) == true) (fun y => A y)
  have o4 : card (fun y => A (y + 0) && ((!adjoin B c y) == true)) =
      card (fun y => ((!adjoin B c y) == true) && A y) := card_congr (fun y => by
    rw [AbelianWalsh.add_zero, Bool.and_comm])
  have out : ∀ y, (((!adjoin B c y) == true) && !A y) = true →
      (!adjoin B c y) = true ∧ S y = false ∧ S (y + c) = false := by
    intro y hy
    rw [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Bool.not_eq_true'] at hy
    have h1 := adj_false hy.1
    exact ⟨by rw [hy.1]; rfl, not_mem_of h.sub hy.2 h1.1,
      not_mem_of h.sub (by rw [h.vp.sa.add_right hcA, hy.2]) h1.2⟩
  intro b hb hbA
  rcases hS.union hc0 with ⟨m, u, e, hm, hu, _, h1⟩ | ⟨x, P, Q, hPQ, _, _, h1⟩ | ⟨x, P, Q, hPQ, _, _, h1⟩
  · have h2 := lin_unique hl hm hlv hu (e := true) (f := e)
      (T := fun y => ((!adjoin B c y) == true) && !A y) (fun x hx => (out x hx).1)
      (fun x hx => h1 x (out x hx).2.1 (out x hx).2.2) (by omega)
    have hbc : S (b + c) = false := not_mem_of h.sub (by rw [h.vp.sa.add_right hcA, hbA])
      (by rw [h.vp.sb.add_left hb, hcB])
    cases h3 : S b
    · have := h1 b h3 hbc
      rw [h2.1, h2.2] at this
      rw [show adjoin B c b = true from adj_of_mem hb] at this; exact Bool.noConfusion this
    · rfl
  · have h2 := hPQ.card_hyp x hl hlv true
    have h3 : card (fun y => ((!adjoin B c y) == true) && !A y) ≤
        card (fun y => vset x P Q y && ((!adjoin B c y) == true)) := card_mono (fun y hy => by
      have h4 := out y hy
      rw [h1, h4.1, h4.2.1, h4.2.2]; rfl)
    omega
  · have h2 := hPQ.card_hyp x hl hlv false
    have m1 := four_disj (X := fun y => B y && !S y) (C := B) (c := d) (d := d')
      (fun x hx => (Bool.and_eq_true _ _ ▸ hx).1) (fun x => h.vp.sb.add_right hdB x)
      (fun x => h.vp.sb.add_right hdB' x)
      (fun x hx => by
        rw [Bool.and_eq_true, Bool.not_eq_true'] at hx
        have := (h.pair d hd hdA hdB x (Or.inr hx.1)).resolve_left (by rw [hx.2]; exact Bool.false_ne_true)
        rw [this]; exact Bool.and_false _)
      (fun x hx => by
        rw [Bool.and_eq_true, Bool.not_eq_true'] at hx
        have := (h.pair d' hd' hdA' hdB' x (Or.inr hx.1)).resolve_left
          (by rw [hx.2]; exact Bool.false_ne_true)
        rw [this]; exact Bool.and_false _)
      (fun x hx => by
        rw [Bool.and_eq_true, Bool.not_eq_true'] at hx
        have := (h.pair (d + d') (add_ne_zero hdd) (h.vp.sa.add _ _ hdA hdA') (h.vp.sb.add _ _ hdB hdB')
          x (Or.inr hx.1)).resolve_left (by rw [hx.2]; exact Bool.false_ne_true)
        rw [AbelianWalsh.add_assoc, this]; exact Bool.and_false _)
    have m2 := card_split B S
    have m3 : card (fun y => (B y && S y) || (B (y + c) && S (y + c))) = 2 * card (fun y => B y && S y) := by
      rw [card_union_disj, card_translate (fun y => B y && S y)]
      · omega
      · intro y h3 h4
        rw [Bool.and_eq_true] at h3 h4
        rw [h.vp.sb.add_left h3.1, hcB] at h4; exact Bool.noConfusion h4.1
    have m4 : card (fun y => (B y && S y) || (B (y + c) && S (y + c))) ≤
        card (fun y => vset x P Q y && ((!adjoin B c y) == false)) := card_mono (fun y hy => by
      rw [h1]
      show ((S y || S (y + c)) && ((!(B y || B (y + c))) == false)) = true
      revert hy
      cases B y <;> cases S y <;> cases B (y + c) <;> cases S (y + c) <;> intro hy <;> first | rfl | exact hy)
    omega

/-- A V-set with nonzero centre: a smaller one contains `S`. -/
theorem Full.smaller (h : Full S A B) (hS : Good S) (hk : 6 ≤ k) {d : V k} (hd : d ≠ 0)
    (hdA : A d = true) (hdB : B d = true) : Smaller S A B := by
  have side : ∀ {A B : Subset k}, Full S A B → A d = true → B d = true → 8 * card B ≤ 2 ^ k →
      Smaller S A B := by
    intro A B h hdA hdB hB
    rcases h.fill hS hB hd hdA hdB with h1 | h1
    · exact h1
    · rcases h.coset hS hB hd hdA hdB with h2 | h2
      · exact h2
      · exact (h.contra hS hd hdA hdB h1 h2).elim
  rcases codim_cases h.vp.sb h.vp.cb with h1 | h1
  · rcases codim_cases h.vp.sa h.vp.ca with h2 | h2
    · exfalso
      have h3 := card_mul h.vp.sa h.vp.sb (IsSub.univ k) (fun _ _ => rfl) (fun _ _ => rfl)
        (fun x _ => h.vp.span x)
      rw [card_univ] at h3
      have h4 : 2 ^ 6 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
      have h5 : 4 ≤ card (fun x => A x && B x) := by
        have h6 : 2 ^ k * (16 * card (fun x => A x && B x)) = 2 ^ k * 2 ^ k := by
          calc 2 ^ k * (16 * card (fun x => A x && B x))
              = 16 * (2 ^ k * card (fun x => A x && B x)) := by rw [Nat.mul_left_comm]
            _ = 16 * (card A * card B) := by rw [h3]
            _ = (4 * card A) * (4 * card B) := by
              rw [Nat.mul_mul_mul_comm]
            _ = 2 ^ k * 2 ^ k := by rw [h1, h2]
        have := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos k) h6
        omega
      have z : IsSub (fun x : V k => decide (x = 0)) := ⟨decide_eq_true rfl, fun x y hx hy => by
        rw [of_decide_eq_true hx, of_decide_eq_true hy]; exact decide_eq_true (AbelianWalsh.add_zero _)⟩
      have z2 := z.card_adj (v := d) (decide_eq_false hd)
      rw [card_zero] at z2
      obtain ⟨d', h6, h7⟩ := exists_mem_not (S := fun x => A x && B x)
        (T := adjoin (fun x : V k => decide (x = 0)) d) (by omega)
      have h8 := adj_false h7
      rw [Bool.and_eq_true] at h6
      have h9 : d ≠ d' := fun e => of_decide_eq_false h8.2 (by rw [e, AbelianWalsh.add_self])
      have f1 := h.fillQuarter hS h1 h2 hd hdA hdB (of_decide_eq_false h8.1) h6.1 h6.2 h9
      have f2 := h.symm.fillQuarter hS h2 h1 hd hdB hdA (of_decide_eq_false h8.1) h6.2 h6.1 h9
      exact h.contra hS hd hdA hdB f1 (fun s s' a1 a2 a3 _ _ _ => by
        rw [f2 s a1 a2] at a3; exact Bool.noConfusion a3)
    · exact (side h.symm hdB hdA h2).symm
  · exact side h hdA hdB h1

/-- A V-set whose axes meet only in the centre point. -/
theorem Full.wedge (h : Full S A B) (hS : Good S) (hk : 6 ≤ k) (hB : 8 * card B ≤ 2 ^ k)
    (h0 : ∀ x, A x = true → B x = true → x = 0) : ∀ y, S y = vset 0 A B y := by
  have hN : 2 ^ 6 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  -- pairs in the union of the axes meet `S`
  have pairs : ∀ c, A c = true → c ≠ 0 → ∀ y, A y = true ∨ B y = true → S y = true ∨ S (y + c) = true := by
    intro c hcA hc y hy
    have hcB : B c = false := by
      cases h1 : B c
      · rfl
      · exact (hc (h0 c hcA h1)).elim
    obtain ⟨t, P, Q, hPQ, hPc, hQc, hPA, hQB, htA, htB, e⟩ := h.side hS hB hcA hcB
    have t0 := h0 t htA htB
    subst t0
    rw [← e, AbelianWalsh.add_zero]
    obtain ⟨p, q, hp, hq, rfl⟩ := hPQ.span y
    rcases hy with hy | hy
    · have hqA : A q = true := by rwa [h.vp.sa.add_left (hPA p hp)] at hy
      refine Or.inl (hPQ.sa.add _ _ hp ?_)
      rcases hQB q hq with h1 | h1
      · rw [h0 q hqA h1]; exact hPQ.sa.zero
      · rw [add_eq_zero.1 (h0 _ (h.vp.sa.add _ _ hqA hcA) h1)]; exact hPc
    · refine Or.inr (hPQ.sb.add _ _ ?_ hq)
      have hpA := hPA p hp
      rcases hQB q hq with h1 | h1
      · rw [h.vp.sb.add_right h1] at hy
        rw [h0 p hpA hy]; exact hPQ.sb.zero
      · have h2 : B (p + c) = true := by
          have := h.vp.sb.add _ _ hy h1
          rwa [show p + q + (q + c) = p + c by simp only [ac]] at this
        rw [add_eq_zero.1 (h0 _ (h.vp.sa.add _ _ hpA hcA) h2)]; exact hQc
  have onB : ∀ b, B b = true → b ≠ 0 → S b = true := by
    intro b hb hb0
    obtain ⟨c, hcA, hcB⟩ := h.vp.exists_left'
    have hbA : A b = false := by
      cases h1 : A b
      · rfl
      · exact (hb0 (h0 b h1 hb)).elim
    refine (pairs c hcA (by rintro rfl; rw [h.vp.sb.zero] at hcB; exact Bool.noConfusion hcB) b
      (Or.inr hb)).resolve_right (fun h2 => ?_)
    rw [not_mem_of h.sub (by rw [h.vp.sa.add_right hcA, hbA]) (by rw [h.vp.sb.add_left hb, hcB])] at h2
    exact Bool.noConfusion h2
  have one : ∀ {m x}, A m = true → S m = false → A x = true → x ≠ m → S x = true := by
    intro m x h1 h2 h3 h4
    cases h5 : S x
    · have := pairs (x + m) (h.vp.sa.add _ _ h3 h1) (add_ne_zero h4) x (Or.inl h3)
      rw [add_cancel, h2, h5] at this
      exact this.elim (fun h => Bool.noConfusion h) (fun h => Bool.noConfusion h)
    · rfl
  by_cases hm : ¬ ∃ m, A m = true ∧ S m = false
  · intro y
    refine Bool.eq_iff_iff.2 ?_
    rw [vset_iff, AbelianWalsh.add_zero]
    refine ⟨h.sub y, fun h1 => ?_⟩
    have onA : A y = true → S y = true := fun h2 => by
      cases h3 : S y
      · exact (hm ⟨y, h2, h3⟩).elim
      · rfl
    rcases h1 with h1 | h1
    · exact onA h1
    · by_cases h2 : y = 0
      · exact onA (by rw [h2]; exact h.vp.sa.zero)
      · exact onB y h1 h2
  exfalso
  replace hm : ∃ m, A m = true ∧ S m = false := by
    by_cases h1 : ∃ m, A m = true ∧ S m = false
    · exact h1
    · exact (hm h1).elim
  obtain ⟨m, hmA, hmS⟩ := hm
  have hmul := card_mul h.vp.sa h.vp.sb (IsSub.univ k) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun x _ => h.vp.span x)
  have hD : card (fun x => A x && B x) = 1 := by
    rw [← card_zero k]
    refine card_congr (fun x => ?_)
    cases h1 : decide (x = 0)
    · cases h2 : (A x && B x)
      · rfl
      · rw [Bool.and_eq_true] at h2
        exact (of_decide_eq_false h1 (h0 x h2.1 h2.2)).elim
    · rw [of_decide_eq_true h1, h.vp.sa.zero, h.vp.sb.zero]; rfl
  rw [card_univ, hD, Nat.mul_one] at hmul
  have hA8 : 8 ≤ card A := by
    refine Nat.le_of_mul_le_mul_left (c := card B) ?_ h.vp.sb.card_pos
    rw [Nat.mul_comm, Nat.mul_comm (card B)]; omega
  have z : IsSub (fun x : V k => decide (x = 0)) := ⟨decide_eq_true rfl, fun x y hx hy => by
    rw [of_decide_eq_true hx, of_decide_eq_true hy]; exact decide_eq_true (AbelianWalsh.add_zero _)⟩
  have z1 := card_adjoin_le (fun x : V k => decide (x = 0)) m
  rw [card_zero] at z1
  obtain ⟨x, hxA, hx⟩ := exists_mem_not (S := A) (T := adjoin (fun x : V k => decide (x = 0)) m) (by omega)
  have hx1 := adj_false hx
  have hx0 : x ≠ 0 := of_decide_eq_false hx1.1
  have hxm : x ≠ m := fun e => of_decide_eq_false hx1.2 (by rw [e, AbelianWalsh.add_self])
  obtain ⟨y, hyB, hyA⟩ := h.vp.symm.exists_left'
  have hxB : B x = false := by
    cases h1 : B x
    · rfl
    · exact (hx0 (h0 x hxA h1)).elim
  have hc0 : x + y ≠ 0 := fun e => by
    rw [add_eq_zero.1 e, hyA] at hxA; exact Bool.noConfusion hxA
  have hmc : S (m + (x + y)) = false := by
    refine not_mem_of h.sub ?_ ?_
    · rw [h.vp.sa.add_left hmA, h.vp.sa.add_left hxA, hyA]
    · rw [← AbelianWalsh.add_assoc, h.vp.sb.add_right hyB]
      cases h1 : B (m + x)
      · rfl
      · exact (hxm (add_eq_zero.1 (h0 _ (h.vp.sa.add _ _ hmA hxA) h1)).symm).elim
  have hAy := h.vp.sa.card_adj hyA
  have hBx := h.vp.sb.card_adj hxB
  have hin : ∀ z, (S z || S (z + (x + y))) = true → adjoin A y z = true ∨ adjoin B x z = true := by
    intro z hz
    unfold adjoin
    rw [Bool.or_eq_true] at hz
    rcases hz with hz | hz
    · rcases h.sub z hz with h1 | h1 <;> rw [h1]
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rcases h.sub _ hz with h1 | h1
      · rw [show z + (x + y) = z + y + x by simp only [ac], h.vp.sa.add_right hxA] at h1
        exact Or.inl (by rw [h1, Bool.or_true])
      · rw [← AbelianWalsh.add_assoc, h.vp.sb.add_right hyB] at h1
        exact Or.inr (by rw [h1, Bool.or_true])
  have inA : ∀ z, A z = true → z ≠ m → (S z || S (z + (x + y))) = true ∧
      (S (z + y) || S (z + y + (x + y))) = true ∨ z = m + x := by
    intro z h1 h2
    by_cases h3 : z = m + x
    · exact Or.inr h3
    · refine Or.inl ⟨by rw [one hmA hmS h1 h2]; rfl, ?_⟩
      rw [show z + y + (x + y) = z + x by simp only [ac], one hmA hmS (h.vp.sa.add _ _ h1 hxA) (fun e => h3 (by
        rw [← e, add_right_cancel'])), Bool.or_true]
  rcases codim_cases h.vp.sa h.vp.ca with h4 | h8
  · -- `A` has codimension two
    have hB4 : card B = 4 := by
      have h5 : card A * (4 * card B) = card A * (4 * 4) := by
        rw [Nat.mul_left_comm, hmul]; omega
      have := Nat.eq_of_mul_eq_mul_left h.vp.sa.card_pos h5
      omega
    have hl := lin_of_big (h.vp.sa.adj y) (by omega)
    obtain ⟨w, hw⟩ := exists_not_mem (T := adjoin A y) (by omega)
    have hlw : (fun x => !adjoin A y x) w = true := by show (!adjoin A y w) = true; rw [hw]; rfl
    have hhyp := card_hyp hl hlw true
    have hsp := card_split (fun z => (!adjoin A y z) == true) (adjoin B x)
    have hsm : card (fun z => ((!adjoin A y z) == true) && adjoin B x z) ≤ card (adjoin B x) :=
      card_mono (fun z hz => (Bool.and_eq_true _ _ ▸ hz).2)
    have out : ∀ z, (((!adjoin A y z) == true) && !adjoin B x z) = true →
        (!adjoin A y z) = true ∧ S z = false ∧ S (z + (x + y)) = false := by
      intro z hz
      rw [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Bool.not_eq_true'] at hz
      refine ⟨by rw [hz.1]; rfl, ?_⟩
      rw [← Bool.or_eq_false_iff]
      cases h5 : (S z || S (z + (x + y)))
      · rfl
      · rcases hin z h5 with h6 | h6
        · rw [hz.1] at h6; exact Bool.noConfusion h6
        · rw [hz.2] at h6; exact Bool.noConfusion h6
    rcases hS.union hc0 with ⟨n, u, e, hn, hu, _, h1⟩ | ⟨t, P, Q, hPQ, _, _, h1⟩ | ⟨t, P, Q, hPQ, _, _, h1⟩
    · have h2 := lin_unique hl hn hlw hu (e := true) (f := e)
        (T := fun z => ((!adjoin A y z) == true) && !adjoin B x z) (fun z hz => (out z hz).1)
        (fun z hz => h1 z (out z hz).2.1 (out z hz).2.2) (by omega)
      have := h1 m hmS hmc
      rw [h2.1, h2.2, show adjoin A y m = true from adj_of_mem hmA] at this
      exact Bool.noConfusion this
    · have h2 := hPQ.card_hyp t hl hlw true
      have h3 : card (fun z => ((!adjoin A y z) == true) && !adjoin B x z) ≤
          card (fun z => vset t P Q z && ((!adjoin A y z) == true)) := card_mono (fun z hz => by
        have h5 := out z hz
        rw [h1, h5.1, h5.2.1, h5.2.2]; rfl)
      omega
    · have h2 := hPQ.card_hyp t hl hlw false
      -- `H` minus two points
      have h3 : card (adjoin A y) ≤ card (fun z => vset t P Q z && ((!adjoin A y z) == false)) +
          card (adjoin (fun z => decide (z + m = 0)) (x + y)) := by
        refine Nat.le_trans (card_mono (T := fun z => (vset t P Q z && ((!adjoin A y z) == false)) ||
          adjoin (fun z => decide (z + m = 0)) (x + y) z) (fun z hz => ?_)) ?_
        · rw [Bool.or_eq_true, Bool.and_eq_true, h1, hz]
          by_cases e1 : z = m
          · exact Or.inr (adj_of_mem (by rw [e1]; exact decide_eq_true (AbelianWalsh.add_self m)))
          by_cases e2 : z = m + (x + y)
          · refine Or.inr ?_
            show (decide (z + m = 0) || decide (z + (x + y) + m = 0)) = true
            rw [Bool.or_eq_true, e2, add_right_cancel']
            exact Or.inr (decide_eq_true (AbelianWalsh.add_self m))
          refine Or.inl ⟨?_, rfl⟩
          rcases adj_cases hz with e3 | e3
          · rw [one hmA hmS e3 e1]; rfl
          · rw [show z + (x + y) = z + y + x by simp only [ac],
              one hmA hmS (h.vp.sa.add _ _ e3 hxA) (fun e4 => e2 (by rw [← e4]; simp only [ac])), Bool.or_true]
        · have := card_union_inter (fun z => vset t P Q z && ((!adjoin A y z) == false))
            (adjoin (fun z => decide (z + m = 0)) (x + y))
          omega
      have h5 := card_adjoin_le (fun z => decide (z + m = 0)) (x + y)
      rw [card_translate (fun z => decide (z = 0)) m, card_zero] at h5
      omega
  · -- both axes are small
    have hbig : VP (adjoin A y) (adjoin B x) := ⟨h.vp.sa.adj y, h.vp.sb.adj x, by omega, by omega, fun z => by
      obtain ⟨a, b, ha, hb, e⟩ := h.vp.span z
      exact ⟨a, b, adj_of_mem ha, adj_of_mem hb, e⟩⟩
    obtain ⟨t, P, Q, hPQ, hPc, hQc, e⟩ := hS.small hc0 (by
      refine Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 (card_mono (T := vset 0 (adjoin A y) (adjoin B x)) ?_))
        (hbig.card_lt 0)
      intro z hz
      rw [vset_iff, AbelianWalsh.add_zero]; exact hin z hz)
    obtain ⟨htA, htB, P', Q', h1, h2, h3, h5, h6⟩ := hPQ.contained hbig (fun z hz => hin z (by
      rw [← e]; exact hz))
    have z2 := card_adjoin_le (adjoin (fun x : V k => decide (x = 0)) m) x
    obtain ⟨a, haA, ha⟩ := exists_mem_not (S := A)
      (T := adjoin (adjoin (fun x : V k => decide (x = 0)) m) x) (by omega)
    have ne : a ≠ 0 ∧ a ≠ m ∧ a ≠ x ∧ a ≠ m + x := by
      have h7 := adj_false ha
      have h8 := adj_false h7.1
      have h9 := adj_false h7.2
      exact ⟨of_decide_eq_false h8.1, fun e => of_decide_eq_false h8.2 (add_eq_zero.2 e),
        fun e => of_decide_eq_false h9.1 (add_eq_zero.2 e),
        fun e => of_decide_eq_false h9.2 (by rw [e]; simp only [ac])⟩
    -- the good points of the large axis
    have gP : ∀ z, A z = true → z ≠ 0 → z ≠ x → z ≠ m → z ≠ m + x →
        P' (z + t) = true ∧ P' (z + y + t) = true := by
      intro z a1 a2 a3 a4 a5
      have b1 := (inA z a1 a4).resolve_right a5
      have b2 : adjoin B x z = false := by
        unfold adjoin
        rw [Bool.or_eq_false_iff]
        constructor
        · cases b3 : B z
          · rfl
          · exact (a2 (h0 z a1 b3)).elim
        · cases b3 : B (z + x)
          · rfl
          · exact (a3 (add_eq_zero.1 (h0 _ (h.vp.sa.add _ _ a1 hxA) b3))).elim
      have b3 : adjoin B x (z + y) = false := by
        rw [(h.vp.sb.adj x).add_right (adj_of_mem hyB), b2]
      rw [← e, h2, ← e, h2, vset_iff, vset_iff] at b1
      refine ⟨b1.1.resolve_right (fun b4 => ?_), b1.2.resolve_right (fun b4 => ?_)⟩
      · have := h5 _ b4; rw [(h.vp.sb.adj x).add_right htB, b2] at this; exact Bool.noConfusion this
      · have := h5 _ b4; rw [(h.vp.sb.adj x).add_right htB, b3] at this; exact Bool.noConfusion this
    have p0 := gP a haA ne.1 ne.2.2.1 ne.2.1 ne.2.2.2
    have Py : P' y = true := by
      have := h1.sa.add _ _ p0.1 p0.2
      rwa [show a + t + (a + y + t) = y by simp only [ac]] at this
    have Px : P' x = true := by
      have := h1.sa.add _ _ (h6 _ hPc hQc).1 Py
      rwa [show x + y + y = x by simp only [ac]] at this
    have Pm : P' m = true := by
      by_cases hm0 : m = 0
      · rw [hm0]; exact h1.sa.zero
      · have := (gP (a + m) (h.vp.sa.add _ _ haA hmA) (add_ne_zero ne.2.1)
          (fun e => ne.2.2.2 (by rw [← e]; simp only [ac])) (fun e => ne.1 (by
            have := congrArg (· + m) e
            simp only [add_right_cancel', AbelianWalsh.add_self] at this; exact this))
          (fun e => ne.2.2.1 (by
            have := congrArg (· + m) e
            simp only [add_right_cancel'] at this
            rw [this]; simp only [ac]))).1
        have := h1.sa.add _ _ p0.1 this
        rwa [show a + t + (a + m + t) = m by simp only [ac]] at this
    have Pt : P' t = true := by
      have : t = 0 ∨ t = x ∨ t = y ∨ t = x + y := by
        rcases adj_cases htA with a1 | a1 <;> rcases adj_cases htB with a2 | a2
        · exact Or.inl (h0 t a1 a2)
        · exact Or.inr (Or.inl (add_eq_zero.1 (h0 _ (h.vp.sa.add _ _ a1 hxA) a2)))
        · exact Or.inr (Or.inr (Or.inl (add_eq_zero.1 (h0 _ a1 (h.vp.sb.add _ _ a2 hyB)))))
        · refine Or.inr (Or.inr (Or.inr (add_eq_zero.1 (h0 _ ?_ ?_))))
          · rw [show t + (x + y) = t + y + x by simp only [ac]]; exact h.vp.sa.add _ _ a1 hxA
          · rw [← AbelianWalsh.add_assoc]; exact h.vp.sb.add _ _ a2 hyB
      rcases this with a1 | a1 | a1 | a1 <;> rw [a1]
      · exact h1.sa.zero
      · exact Px
      · exact Py
      · exact h1.sa.add _ _ Px Py
    have : vset t P Q m = true := by rw [h2, vset_iff]; exact Or.inl (h1.sa.add _ _ Pm Pt)
    rw [e, hmS, hmc] at this; exact Bool.noConfusion this

end

/-- **A good set inside a V-set is a V-set.** -/
theorem Good.inVSet {k : Nat} (hk : 6 ≤ k) : ∀ (n : Nat) {S : Subset k}, Good S → ∀ (x : V k)
    (A B : Subset k), VP A B → (∀ y, S y = true → vset x A B y = true) → card (vset x A B) ≤ n →
    ∃ x A B, VP A B ∧ ∀ y, S y = vset x A B y := by
  intro n
  induction n with
  | zero =>
    intro S _ x A B h _ h2
    have := card_pos (S := vset x A B) (x := x)
      (vset_iff.2 (Or.inl (by rw [AbelianWalsh.add_self]; exact h.sa.zero)))
    omega
  | succ n ih =>
    intro S hS x A B h h1 h2
    -- move the centre to the origin
    have sh : ∀ (x y : V k) (A B : Subset k), vset x A B y = vset 0 A B (y + x) := fun x y A B => by
      unfold vset; rw [AbelianWalsh.add_zero]
    have hS' := hS.translate x
    have hin : ∀ y, S (y + x) = true → A y = true ∨ B y = true := fun y hy => by
      have := h1 _ hy; rwa [vset_iff, add_right_cancel'] at this
    have hcard : card (vset 0 A B) ≤ n + 1 := by
      rw [← card_translate _ x, ← card_congr (fun y => sh x y A B)]; exact h2
    have back : (∃ t A B, VP A B ∧ ∀ y, S (y + x) = vset t A B y) →
        ∃ x A B, VP A B ∧ ∀ y, S y = vset x A B y := by
      rintro ⟨t, P, Q, h3, h4⟩
      refine ⟨t + x, P, Q, h3, fun y => ?_⟩
      have := h4 (y + x)
      rw [add_right_cancel'] at this
      rw [this]; unfold vset; rw [show y + x + t = y + (t + x) by simp only [ac]]
    have small : Smaller (fun y => S (y + x)) A B → ∃ x A B, VP A B ∧ ∀ y, S y = vset x A B y := by
      rintro ⟨t, P, Q, h3, h4, h5⟩
      exact back (ih hS' t P Q h3 h4 (by omega))
    by_cases hf : ∃ c, c ≠ 0 ∧ A c = true ∧ B c = true ∧ ∃ y, (A y = true ∨ B y = true) ∧
        S (y + x) = false ∧ S (y + c + x) = false
    · obtain ⟨c, hc, hcA, hcB, y, hy, hy1, hy2⟩ := hf
      have inv : ∀ z, (S (z + x) || S (z + c + x)) = true → A z = true ∨ B z = true := by
        intro z hz
        rw [Bool.or_eq_true] at hz
        rcases hz with hz | hz
        · exact hin z hz
        · have := hin _ hz; rwa [h.sa.add_right hcA, h.sb.add_right hcB] at this
      obtain ⟨t, P, Q, h3, _, _, h4⟩ := hS'.small hc (Nat.lt_of_le_of_lt
        (Nat.mul_le_mul_left 2 (card_mono (T := vset 0 A B) (fun z hz =>
          vset_iff.2 (by rw [AbelianWalsh.add_zero]; exact inv z hz)))) (h.card_lt 0))
      refine small ⟨t, P, Q, h3, fun z hz => (h4 z).trans (by
        show (S (z + x) || S (z + c + x)) = true
        rw [show S (z + x) = true from hz]; rfl), card_lt (y := y) (fun z hz => ?_) ?_ ?_⟩
      · have h5 := (h4 z).symm.trans hz
        rw [vset_iff, AbelianWalsh.add_zero]; exact inv z h5
      · rw [vset_iff, AbelianWalsh.add_zero]; exact hy
      · exact (h4 y).trans (by show (S (y + x) || S (y + c + x)) = false; rw [hy1, hy2]; rfl)
    · have full : Full (fun y => S (y + x)) A B := ⟨h, hin, fun c hc hcA hcB y hy => by
        refine Bool.or_eq_true _ _ ▸ Bool.of_not_eq_false (fun h3 => ?_)
        rw [Bool.or_eq_false_iff] at h3
        exact hf ⟨c, hc, hcA, hcB, y, hy, h3.1, h3.2⟩⟩
      by_cases h0 : ∃ d, d ≠ 0 ∧ A d = true ∧ B d = true
      · obtain ⟨d, hd, hdA, hdB⟩ := h0
        exact small (full.smaller hS' hk hd hdA hdB)
      · have h0' : ∀ x, A x = true → B x = true → x = 0 := fun x h3 h4 => by
          by_cases h5 : x = 0
          · exact h5
          · exact (h0 ⟨x, h5, h3, h4⟩).elim
        have h3 := card_mul h.sa h.sb (IsSub.univ k) (fun _ _ => rfl) (fun _ _ => rfl)
          (fun x _ => h.span x)
        rcases codim_cases h.sb h.cb with h4 | h4
        · rcases codim_cases h.sa h.ca with h5 | h5
          · exfalso
            have hN : 2 ^ 6 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
            have h6 : card (fun x => A x && B x) = 1 := by
              rw [← card_zero k]
              refine card_congr (fun x => Bool.eq_iff_iff.2 ?_)
              rw [Bool.and_eq_true, decide_eq_true_iff]
              exact ⟨fun h => h0' x h.1 h.2, fun h' => by rw [h']; exact ⟨h.sa.zero, h.sb.zero⟩⟩
            rw [card_univ, h6, Nat.mul_one] at h3
            have h7 : 2 ^ k * 2 ^ k = 2 ^ k * 16 := by
              calc 2 ^ k * 2 ^ k = (4 * card A) * (4 * card B) := by rw [h4, h5]
                _ = 16 * (card A * card B) := by rw [Nat.mul_mul_mul_comm]
                _ = 2 ^ k * 16 := by rw [h3, Nat.mul_comm]
            have := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos k) h7
            omega
          · refine back ⟨0, A, B, h, fun y => ?_⟩
            rw [vset_symm]
            exact full.symm.wedge hS' hk h5 (fun x h6 h7 => h0' x h7 h6) y
        · exact back ⟨0, A, B, h, full.wedge hS' hk h4 h0'⟩

end AbelianWalsh
