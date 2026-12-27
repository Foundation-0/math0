import AbelianWalsh.Skew

/-
A nondegenerate set with neither colour in a V-set has a colour that contains a flat of codimension two.
-/

namespace AbelianWalsh

/-- A shape whose hyperplane is parallel to both `a` and `v`, or whose centre contains both. -/
def Shape2 {k : Nat} (a v : V k) (Y : Subset k) : Prop :=
  (∃ l w e b, Lin l ∧ l w = true ∧ l a = false ∧ l v = false ∧ ∀ x, l x = e → Y x = b) ∨
  ∃ x A B b, VP A B ∧ A a = true ∧ B a = true ∧ A v = true ∧ B v = true ∧ ∀ y, vset x A B y = (Y y ^^ b)

section
variable {k : Nat} {S L A B : Subset k} {a : V k}

/-- No translate of a codimension-two subspace inside `S`. -/
def NoFlat (S : Subset k) : Prop :=
  ∀ (J : Subset k) (x : V k), IsSub J → 4 * card J = 2 ^ k → ∃ y, J y = true ∧ S (y + x) = false

/-- Largest value of a function on a nonempty decidable set. -/
theorem exists_max (f : V k → Nat) (p : V k → Prop) [DecidablePred p] :
    ∀ n, (∀ c, p c → f c ≤ n) → (∃ c, p c) → ∃ c, p c ∧ ∀ d, p d → f d ≤ f c := by
  intro n
  induction n with
  | zero =>
    rintro h ⟨c, hc⟩
    exact ⟨c, hc, fun d hd => Nat.le_trans (h d hd) (Nat.zero_le _)⟩
  | succ n ih =>
    intro h h0
    by_cases h1 : ∃ c, p c ∧ f c = n + 1
    · obtain ⟨c, hc, e⟩ := h1
      exact ⟨c, hc, fun d hd => by rw [e]; exact h d hd⟩
    · exact ih (fun c hc => Nat.le_of_lt_succ (Nat.lt_of_le_of_ne (h c hc) (fun e => h1 ⟨c, hc, e⟩))) h0

/-- A flat cut out by two different functionals. -/
theorem two_lin {l m : V k → Bool} (hl : Lin l) (hm : Lin m) {v w z : V k} (hv : l v = true)
    (hw : m w = true) (hz : l z ≠ m z) (e f : Bool) (hS : ∀ y, l y = e → m y = f → S y = true) :
    ¬ NoFlat S := by
  -- a point where only `m` is one, and one where only `l` is one
  obtain ⟨p, p1, p2⟩ : ∃ p, l p = false ∧ m p = true := by
    cases h1 : l z <;> cases h2 : m z <;> rw [h1, h2] at hz
    · exact (hz rfl).elim
    · exact ⟨z, h1, h2⟩
    · cases h3 : l w
      · exact ⟨w, h3, hw⟩
      · exact ⟨w + z, by rw [hl, h3, h1]; rfl, by rw [hm, hw, h2]; rfl⟩
    · exact (hz rfl).elim
  obtain ⟨q, q1, q2⟩ : ∃ q, l q = true ∧ m q = false := by
    cases h1 : m v
    · exact ⟨v, hv, h1⟩
    · exact ⟨v + p, by rw [hl, hv, p1]; rfl, by rw [hm, h1, p2]; rfl⟩
  have h1 := card_hyp hl hv false
  have h2 := card_half hm p2 hl.isSub (show ker l p = true by unfold ker; rw [p1]; rfl) 0 false
  have h3 : card (fun y => ker l y && ker m y) = card (fun y => ker l (y + 0) && (m y == false)) :=
    card_congr (fun y => by unfold ker; rw [AbelianWalsh.add_zero]; cases m y <;> rfl)
  have h4 : card (ker l) = card (fun y => l y == false) :=
    card_congr (fun y => by unfold ker; cases l y <;> rfl)
  intro hN
  obtain ⟨y, hy, hy'⟩ := hN (fun y => ker l y && ker m y) (smul e q + smul f p) (hl.isSub.inter hm.isSub) (by omega)
  rw [Bool.and_eq_true] at hy
  unfold ker at hy
  rw [Bool.not_eq_true', Bool.not_eq_true'] at hy
  have s1 : l (smul e q + smul f p) = e := by
    unfold smul; cases e <;> cases f <;> simp [hl _ _, q1, p1, hl.zero]
  have s2 : m (smul e q + smul f p) = f := by
    unfold smul; cases e <;> cases f <;> simp [hm _ _, q2, p2, hm.zero]
  rw [hS _ (by rw [hl, hy.1, s1, Bool.false_xor]) (by rw [hm, hy.2, s2, Bool.false_xor])] at hy'
  exact Bool.noConfusion hy'

/-- The pairs of `S` in direction `c`. -/
def pairsOf (S : Subset k) (c : V k) : Subset k := fun y => S y && S (y + c)

/-- With many pairs, or in dimension six, only the hyperplane shape is possible. -/
theorem Core.flatShape (h : Core S) (hN : NoFlat S) {c : V k} (hc : c ≠ 0)
    (hs : 2 ^ k ≤ 4 * card (pairsOf S c) ∨ k = 6) :
    ∃ l v e, Lin l ∧ l v = true ∧ l c = false ∧ ∀ x, S x = true → S (x + c) = true → l x = e := by
  rcases h.inter c hc with h1 | ⟨x, A, B, hAB, hA, hB, h1⟩
  · exact h1
  exfalso
  have small : ∀ {A : Subset k}, IsSub A → 4 * card A ≤ 2 ^ k → (∀ y, A y = true → S (y + x) = true) →
      8 * card A ≤ 2 ^ k := by
    intro A hA cA h2
    rcases codim_cases hA cA with h3 | h3
    · obtain ⟨y, hy, hy'⟩ := hN A x hA h3
      rw [h2 y hy] at hy'; exact Bool.noConfusion hy'
    · exact h3
  have a8 := small hAB.sa hAB.ca (fun y hy => ((h1 _).1 (vset_iff.2 (Or.inl (by rwa [add_right_cancel'])))).1)
  have b8 := small hAB.sb hAB.cb (fun y hy => ((h1 _).1 (vset_iff.2 (Or.inr (by rwa [add_right_cancel'])))).1)
  rcases hs with hs | hs
  · have h2 := hAB.card_lt' a8 b8 x
    have h3 : card (pairsOf S c) = card (vset x A B) := card_congr (fun y => Bool.eq_iff_iff.2 (by
      unfold pairsOf; rw [Bool.and_eq_true, h1]))
    omega
  · subst hs
    have h2 := card_mul hAB.sa hAB.sb (IsSub.univ 6) (fun _ _ => rfl) (fun _ _ => rfl) (fun x _ => hAB.span x)
    rw [card_univ] at h2
    have h3 := card_adjoin_le (fun x : V 6 => decide (x = 0)) c
    have h4 : 2 ≤ card (fun y => A y && B y) := by
      have z : IsSub (fun x : V 6 => decide (x = 0)) := ⟨decide_eq_true rfl, fun x y hx hy => by
        rw [of_decide_eq_true hx, of_decide_eq_true hy]; exact decide_eq_true (AbelianWalsh.add_zero _)⟩
      have h5 := z.card_adj (v := c) (decide_eq_false hc)
      rw [card_zero] at h5
      have h6 : card (adjoin (fun x : V 6 => decide (x = 0)) c) ≤ card (fun y => A y && B y) :=
        card_mono (fun y hy => by
          rcases adj_cases hy with h7 | h7
          · rw [of_decide_eq_true h7]; exact and_mk hAB.sa.zero hAB.sb.zero
          · rw [add_eq_zero.1 (of_decide_eq_true h7)]; exact and_mk hA hB)
      omega
    have h5 : card A * card B ≤ 8 * 8 := Nat.mul_le_mul (by omega) (by omega)
    omega

/-- The position reached by maximising the number of pairs. -/
structure Grid (S A B : Subset k) (l : V k → Bool) (a : V k) : Prop where
  core : Core S
  nS : NoFlat S
  nT : NoFlat (comp S)
  hl : Lin l
  hv : ∃ v, l v = true
  ax : Axes (ker l) A B
  cA : 4 * card A ≤ card (ker l)
  cB : 4 * card B ≤ card (ker l)
  ha0 : a ≠ 0
  haA : A a = true
  haB : B a = true
  pa : ∀ y, (S y = true ∧ S (y + a) = true) ↔ (l y = false ∧ A y = false ∧ B y = false)
  max : ∀ c, c ≠ 0 → card (pairsOf S c) ≤ card (pairsOf S a)

theorem Grid.symm {l : V k → Bool} (h : Grid S A B l a) : Grid S B A l a :=
  ⟨h.core, h.nS, h.nT, h.hl, h.hv, h.ax.symm, h.cB, h.cA, h.ha0, h.haB, h.haA,
    fun y => by rw [h.pa, And.comm (a := A y = false)], h.max⟩

theorem ker_iff {l : V k → Bool} {y : V k} : ker l y = true ↔ l y = false := by
  unfold ker; rw [Bool.not_eq_true']

theorem Grid.cL {l : V k → Bool} (h : Grid S A B l a) : 2 * card (ker l) = 2 ^ k := by
  obtain ⟨v, hv⟩ := h.hv
  rw [← card_hyp h.hl hv false, card_congr (T := fun y => l y == false)]
  exact fun x => by unfold ker; cases l x <;> rfl

theorem Grid.la {l : V k → Bool} (h : Grid S A B l a) {y : V k} (hy : A y = true) : l y = false :=
  ker_iff.1 (h.ax.la y hy)

/-- The pairs along every centre direction are those along `a`. -/
theorem Grid.centre {l : V k → Bool} (h : Grid S A B l a) {c : V k} (hc : c ≠ 0) (hA : A c = true)
    (hB : B c = true) : ∀ y, (S y = true ∧ S (y + c) = true) ↔ (l y = false ∧ A y = false ∧ B y = false) := by
  have inv : ∀ y, (l y = false ∧ A y = false ∧ B y = false) →
      (l (y + c) = false ∧ A (y + c) = false ∧ B (y + c) = false) := fun y hy =>
    ⟨by rw [h.hl, hy.1, h.la hA]; rfl, by rw [h.ax.sa.add_right hA, hy.2.1], by rw [h.ax.sb.add_right hB, hy.2.2]⟩
  have sub : ∀ y, pairsOf S a y = true → pairsOf S c y = true := fun y hy => by
    unfold pairsOf at *
    rw [Bool.and_eq_true] at *
    have h1 := (h.pa y).1 hy
    exact ⟨hy.1, ((h.pa _).2 (inv y h1)).1⟩
  intro y
  refine ⟨fun hy => ?_, fun hy => ⟨((h.pa y).2 hy).1, ((h.pa _).2 (inv y hy)).1⟩⟩
  rw [← h.pa]
  cases h1 : pairsOf S a y
  · have := card_lt sub (y := y) (by unfold pairsOf; exact and_mk hy.1 hy.2) h1
    have := h.max c hc
    omega
  · unfold pairsOf at h1; rwa [Bool.and_eq_true] at h1

/-- The centre is `{0, a}`. -/
theorem Grid.small {l : V k → Bool} (h : Grid S A B l a) : ∀ c, A c = true → B c = true → c = 0 ∨ c = a := by
  intro a2 hA2 hB2
  by_cases h1 : a2 = 0
  · exact Or.inl h1
  by_cases h2 : a2 = a
  · exact Or.inr h2
  exfalso
  have hN := Nat.two_pow_pos k
  have cL := h.cL
  have n3 : a + a2 ≠ 0 := add_ne_zero (Ne.symm h2)
  have hA3 := h.ax.sa.add _ _ h.haA hA2
  have hB3 := h.ax.sb.add _ _ h.haB hB2
  -- outside the pairs, the complement has many pairs in each centre direction
  have mk : ∀ {c d : V k}, c ≠ 0 → A c = true → B c = true → d ≠ 0 → A d = true → B d = true → c + d ≠ 0 →
      ∃ m w e, Lin m ∧ m w = true ∧ ∀ y, S y = false → S (y + c) = false → m y = e := by
    intro c d hc cA cB hd dA dB hcd
    have ce := h.centre hc cA cB
    have ed := h.centre hd dA dB
    have ecd := h.centre hcd (h.ax.sa.add _ _ cA dA) (h.ax.sb.add _ _ cB dB)
    -- `M`: the points outside the pairs
    have hM : card (ker l) ≤ card (fun y => l y || (A y || B y)) := by
      have h3 := card_compl (fun y => l y || (A y || B y))
      have h4 := card_mono (S := fun y => !(l y || (A y || B y))) (T := ker l) (fun y hy => by
        rw [Bool.not_eq_true', Bool.or_eq_false_iff] at hy; exact ker_iff.2 hy.1)
      omega
    have inv : ∀ {c}, A c = true → B c = true → ∀ y, (l (y + c) || (A (y + c) || B (y + c))) = (l y || (A y || B y)) :=
      fun {c} cA cB y => by rw [h.hl, h.la cA, h.ax.sa.add_right cA, h.ax.sb.add_right cB, Bool.xor_false]
    have none : ∀ {c}, (∀ y, (S y = true ∧ S (y + c) = true) ↔ (l y = false ∧ A y = false ∧ B y = false)) →
        ∀ y, (S y && (l y || (A y || B y))) = true → (S (y + c) && (l (y + c) || (A (y + c) || B (y + c)))) = false := by
      intro c he y hy
      rw [Bool.and_eq_true] at hy
      cases h3 : S (y + c)
      · rfl
      · have := (he y).1 ⟨hy.1, h3⟩
        rw [this.1, this.2.1, this.2.2] at hy; exact Bool.noConfusion hy.2
    have h3 := four_disj (X := fun y => S y && (l y || (A y || B y))) (C := fun y => l y || (A y || B y))
      (fun y hy => (Bool.and_eq_true _ _ ▸ hy).2) (inv cA cB) (inv dA dB) (none ce) (none ed)
      (fun y hy => by rw [AbelianWalsh.add_assoc]; exact none ecd y hy)
    have h4 := card_adjoin_le (fun y => S y && (l y || (A y || B y))) c
    have h5 := card_split (fun y => l y || (A y || B y)) (adjoin (fun y => S y && (l y || (A y || B y))) c)
    have h6 := card_mono (S := fun y => (l y || (A y || B y)) && adjoin (fun y => S y && (l y || (A y || B y))) c y)
      (T := adjoin (fun y => S y && (l y || (A y || B y))) c) (fun y hy => (Bool.and_eq_true _ _ ▸ hy).2)
    have h7 := card_mono (S := fun y => (l y || (A y || B y)) && !adjoin (fun y => S y && (l y || (A y || B y))) c y)
      (T := pairsOf (comp S) c) (fun y hy => by
        rw [Bool.and_eq_true, Bool.not_eq_true'] at hy
        have h8 := adj_false hy.2
        rw [inv cA cB y, hy.1, Bool.and_true, Bool.and_true] at h8
        unfold pairsOf comp; rw [h8.1, h8.2]; rfl)
    obtain ⟨m, w, e, g1, g2, _, g3⟩ := h.core.compl.flatShape h.nT hc (Or.inl (by omega))
    exact ⟨m, w, e, g1, g2, fun y h8 h9 => g3 y (by unfold comp; rw [h8]; rfl) (by unfold comp; rw [h9]; rfl)⟩
  -- two such hyperplanes are complementary
  have opp : ∀ {c d : V k} {m n : V k → Bool} {w w' : V k} {e f : Bool}, c ≠ 0 → A c = true → B c = true →
      A d = true → B d = true → c + d ≠ 0 → Lin m → m w = true → Lin n → n w' = true →
      (∀ y, S y = false → S (y + c) = false → m y = e) → (∀ y, S y = false → S (y + d) = false → n y = f) →
      (∀ y, m y = n y) ∧ f = !e := by
    intro c d m n w w' e f hc cA cB dA dB hcd hm hw hn hw' g1 g2
    have inS : ∀ y, m y = (!e) → n y = (!f) → S y = true := by
      intro y y1 y2
      cases h3 : S y
      · exfalso
        have h4 : S (y + c) = true := by
          cases h4 : S (y + c)
          · rw [g1 y h3 h4] at y1; cases e <;> exact Bool.noConfusion y1
          · rfl
        have h5 : S (y + d) = true := by
          cases h5 : S (y + d)
          · rw [g2 y h3 h5] at y2; cases f <;> exact Bool.noConfusion y2
          · rfl
        have h6 := (h.centre hcd (h.ax.sa.add _ _ cA dA) (h.ax.sb.add _ _ cB dB) (y + c)).1
          ⟨h4, by rw [show y + c + (c + d) = y + d by simp only [ac]]; exact h5⟩
        rw [h.hl, h.la cA, Bool.xor_false, h.ax.sa.add_right cA, h.ax.sb.add_right cB] at h6
        rw [((h.pa y).2 h6).1] at h3; exact Bool.noConfusion h3
      · rfl
    by_cases h3 : ∃ z, m z ≠ n z
    · obtain ⟨z, hz⟩ := h3
      exact (two_lin hm hn hw hw' hz (!e) (!f) inS h.nS).elim
    · have eq : ∀ y, m y = n y := fun y => by
        by_cases h4 : m y = n y
        · exact h4
        · exact (h3 ⟨y, h4⟩).elim
      refine ⟨eq, ?_⟩
      by_cases h4 : f = !e
      · exact h4
      · have h5 : f = e := by cases f <;> cases e <;> first | rfl | exact (h4 rfl).elim
        obtain ⟨y, y1, y2⟩ := h.core.hyp m w (!e) false hm hw
        rw [inS y y1 (by rw [← eq, y1, h5])] at y2; exact Bool.noConfusion y2
  obtain ⟨m1, w1, e1, a1, b1, g1⟩ := mk h.ha0 h.haA h.haB h1 hA2 hB2 n3
  obtain ⟨m2, w2, e2, a2', b2, g2⟩ := mk h1 hA2 hB2 h.ha0 h.haA h.haB (by rw [AbelianWalsh.add_comm]; exact n3)
  obtain ⟨m3, w3, e3, a3, b3, g3⟩ := mk n3 hA3 hB3 h.ha0 h.haA h.haB (by
    rw [show a + a2 + a = a2 by simp only [ac]]; exact h1)
  have r1 := (opp h.ha0 h.haA h.haB hA2 hB2 n3 a1 b1 a2' b2 g1 g2).2
  have r2 := (opp h.ha0 h.haA h.haB hA3 hB3 (by rw [add_cancel]; exact h1) a1 b1 a3 b3 g1 g3).2
  have r3 := (opp h1 hA2 hB2 hA3 hB3 (by
    rw [show a2 + (a + a2) = a by simp only [ac]]; exact h.ha0) a2' b2 a3 b3 g2 g3).2
  rw [r1, r2] at r3; cases e1 <;> exact Bool.noConfusion r3

/-- If the part of `S` outside the hyperplane has no pairs along the axis `A`, a flat appears. -/
theorem Grid.star {l : V k → Bool} (h : Grid S A B l a) (hA : 8 ≤ card A)
    (h1 : ∀ c, c ≠ 0 → A c = true → ∀ y, S y = true → S (y + c) = true → l y = false) : False := by
  have hN := Nat.two_pow_pos k
  have cL := h.cL
  obtain ⟨v, hv⟩ := h.hv
  have cO := card_hyp h.hl hv true
  have cO' : card (fun y => l y == true) = card l := card_congr (fun y => by cases l y <;> rfl)
  have z : IsSub (fun x : V k => decide (x = 0)) := ⟨decide_eq_true rfl, fun x y hx hy => by
    rw [of_decide_eq_true hx, of_decide_eq_true hy]; exact decide_eq_true (AbelianWalsh.add_zero _)⟩
  -- three independent directions
  have k1 := z.card_adj (v := a) (decide_eq_false h.ha0)
  rw [card_zero] at k1
  obtain ⟨b, hb, hb'⟩ := exists_mem_not (S := A) (T := adjoin (fun x => decide (x = 0)) a) (by omega)
  have k2 := card_adjoin_le (adjoin (fun x : V k => decide (x = 0)) a) b
  obtain ⟨c, hc, hc'⟩ := exists_mem_not (S := A) (T := adjoin (adjoin (fun x => decide (x = 0)) a) b) (by omega)
  have b1 := adj_false hb'
  have c1 := adj_false hc'
  have c2 := adj_false c1.1
  have c3 := adj_false c1.2
  have nn : ∀ {x : V k}, decide (x = 0) = false → x ≠ 0 := fun h => of_decide_eq_false h
  have linv : ∀ {c}, A c = true → ∀ y, l (y + c) = l y := fun {c} hc y => by rw [h.hl, h.la hc, Bool.xor_false]
  have aA := h.haA
  -- `S` outside the hyperplane is thin
  have thin : 8 * card (fun y => S y && l y) ≤ card l := by
    have no : ∀ {d}, d ≠ 0 → A d = true → ∀ y, (S y && l y) = true → (S (y + d) && l (y + d)) = false := by
      intro d hd hdA y hy
      rw [Bool.and_eq_true] at hy
      cases h2 : S (y + d)
      · rfl
      · rw [h1 d hd hdA y hy.1 h2] at hy; exact Bool.noConfusion hy.2
    have e1 : card (adjoin (fun y => S y && l y) a) = 2 * card (fun y => S y && l y) := by
      unfold adjoin
      rw [card_union_disj, card_translate (fun y => S y && l y)]
      · omega
      · exact fun y h2 h3 => bnt (no h.ha0 aA y h2) h3
    have sp : ∀ {d}, d ≠ 0 → d + a ≠ 0 → A d = true → ∀ y, adjoin (fun y => S y && l y) a y = true →
        adjoin (fun y => S y && l y) a (y + d) = false := by
      intro d hd hda hdA y hy
      have hdaA := h.ax.sa.add _ _ hdA aA
      unfold adjoin
      rw [Bool.or_eq_false_iff]
      rcases adj_cases hy with h2 | h2
      · exact ⟨no hd hdA y h2, by rw [AbelianWalsh.add_assoc]; exact no hda hdaA y h2⟩
      · refine ⟨?_, ?_⟩
        · have := no hda hdaA _ h2; rwa [show y + a + (d + a) = y + d by simp only [ac]] at this
        · have := no hd hdA _ h2; rwa [show y + a + d = y + d + a by simp only [ac]] at this
    have := four_disj (X := adjoin (fun y => S y && l y) a) (C := l) (c := b) (d := c)
      (fun y hy => by
        rcases adj_cases hy with h2 | h2
        · exact (Bool.and_eq_true _ _ ▸ h2).2
        · have := (Bool.and_eq_true _ _ ▸ h2).2; rwa [linv aA] at this)
      (linv hb) (linv hc) (sp (nn b1.1) (nn b1.2) hb) (sp (nn c2.1) (nn c2.2) hc) (fun y hy => by
        rw [AbelianWalsh.add_assoc]
        refine sp (d := b + c) ?_ ?_ (h.ax.sa.add _ _ hb hc) y hy
        · rw [AbelianWalsh.add_comm]; exact nn c3.1
        · rw [show b + c + a = c + b + a by simp only [ac]]; exact nn c3.2)
    omega
  -- hence the complement has no pairs inside the hyperplane
  have inL : ∀ d, d ≠ 0 → A d = true → ∀ y, S y = false → S (y + d) = false → l y = true := by
    intro d hd hdA
    have e1 := card_adjoin_le (fun y => S y && l y) d
    have e2 := card_split l (adjoin (fun y => S y && l y) d)
    have e3 := card_mono (S := fun y => l y && adjoin (fun y => S y && l y) d y)
      (T := adjoin (fun y => S y && l y) d) (fun y hy => (Bool.and_eq_true _ _ ▸ hy).2)
    have get : ∀ y, (l y && !adjoin (fun y => S y && l y) d y) = true → l y = true ∧ S y = false ∧ S (y + d) = false := by
      intro y hy
      rw [Bool.and_eq_true, Bool.not_eq_true'] at hy
      have h2 := adj_false hy.2
      rw [linv hdA, hy.1, Bool.and_true, Bool.and_true] at h2
      exact ⟨hy.1, h2⟩
    have e4 := card_mono (S := fun y => l y && !adjoin (fun y => S y && l y) d y) (T := pairsOf (comp S) d)
      (fun y hy => by have := (get y hy).2; unfold pairsOf comp; rw [this.1, this.2]; rfl)
    obtain ⟨m, w, e, hm, hw, _, g⟩ := h.core.compl.flatShape h.nT hd (Or.inl (by omega))
    have g' : ∀ y, S y = false → S (y + d) = false → m y = e := fun y h2 h3 =>
      g y (by unfold comp; rw [h2]; rfl) (by unfold comp; rw [h3]; rfl)
    have u := lin_unique h.hl hm hv hw (e := true) (f := e)
      (T := fun y => l y && !adjoin (fun y => S y && l y) d y) (fun y hy => (get y hy).1)
      (fun y hy => g' y (get y hy).2.1 (get y hy).2.2) (by omega)
    intro y h2 h3
    rw [← u.1, g' y h2 h3, u.2]
  -- at most one point of `A` is missing
  obtain ⟨t, ht, hB⟩ : ∃ t, A t = true ∧ ∀ y, l y = false → S y = false → B y = true ∨ y = t := by
    have key : ∀ y, l y = false → S y = false → A y = true ∨ B y = true := by
      intro y h2 h3
      cases h4 : A y
      · cases h5 : B y
        · rw [((h.pa y).2 ⟨h2, h4, h5⟩).1] at h3; exact Bool.noConfusion h3
        · exact Or.inr rfl
      · exact Or.inl rfl
    by_cases h2 : ∃ t, A t = true ∧ S t = false
    · obtain ⟨t, ht, htS⟩ := h2
      refine ⟨t, ht, fun y h3 h4 => ?_⟩
      rcases key y h3 h4 with h5 | h5
      · by_cases h6 : y = t
        · exact Or.inr h6
        · have := inL (y + t) (add_ne_zero h6) (h.ax.sa.add _ _ h5 ht) y h4 (by rw [add_cancel]; exact htS)
          rw [h3] at this; exact Bool.noConfusion this
      · exact Or.inl h5
    · refine ⟨0, h.ax.sa.zero, fun y h3 h4 => ?_⟩
      rcases key y h3 h4 with h5 | h5
      · exact (h2 ⟨y, h5, h4⟩).elim
      · exact Or.inl h5
  have e1 := card_adjoin_le B t
  have cB := h.cB
  obtain ⟨w, hw, hw'⟩ := exists_mem_not (S := ker l) (T := adjoin B t) (by omega)
  obtain ⟨m, hm, hmw, hm0⟩ := exists_lin (h.ax.sb.adj t) hw'
  refine two_lin (S := S) h.hl hm hv hmw (z := w) (by rw [ker_iff.1 hw, hmw]; exact Bool.false_ne_true)
    false true (fun y h2 h3 => ?_) h.nS
  cases h4 : S y
  · rcases hB y h2 h4 with h5 | h5
    · rw [hm0 y (adj_of_mem h5)] at h3; exact Bool.noConfusion h3
    · rw [h5, hm0 t (adj_self h.ax.sb t)] at h3; exact Bool.noConfusion h3
  · rfl

/-- Pairs along a direction of the axis `A` outside the centre, inside the hyperplane. -/
theorem Grid.along {l : V k → Bool} (h : Grid S A B l a) {c : V k} (hc : A c = true) (hcB : B c = false) :
    (∀ y, l y = false → A y = false → adjoin B c y = false → S y = true ∧ S (y + c) = true) ∧
      card (ker l) + 4 ≤ card (fun y => (!l y && !(A y || adjoin B c y))) + card A + 2 * card B := by
  refine ⟨fun y h1 h2 h3 => ?_, ?_⟩
  · have h4 := adj_false h3
    exact ⟨((h.pa y).2 ⟨h1, h2, h4.1⟩).1, ((h.pa (y + c)).2 ⟨by rw [h.hl, h1, h.la hc]; rfl,
      by rw [h.ax.sa.add_right hc, h2], h4.2⟩).1⟩
  · have e1 := card_split (ker l) (fun y => A y || adjoin B c y)
    have e2 := card_mono (S := fun y => ker l y && (A y || adjoin B c y)) (T := fun y => A y || adjoin B c y)
      (fun y hy => (Bool.and_eq_true _ _ ▸ hy).2)
    have e3 := card_union_inter A (adjoin B c)
    have e4 := h.ax.sb.card_adj hcB
    have z : IsSub (fun x : V k => decide (x = 0)) := ⟨decide_eq_true rfl, fun x y hx hy => by
      rw [of_decide_eq_true hx, of_decide_eq_true hy]; exact decide_eq_true (AbelianWalsh.add_zero _)⟩
    have e5 := z.card_adj (v := a) (decide_eq_false h.ha0)
    rw [card_zero] at e5
    have e6 := (z.adj a).card_adj (v := c) (by
      unfold adjoin
      rw [Bool.or_eq_false_iff]
      refine ⟨decide_eq_false ?_, decide_eq_false ?_⟩
      · rintro rfl; rw [h.ax.sb.zero] at hcB; exact Bool.noConfusion hcB
      · intro e; rw [add_eq_zero.1 e, h.haB] at hcB; exact Bool.noConfusion hcB)
    have e7 := card_mono (S := adjoin (adjoin (fun x : V k => decide (x = 0)) a) c)
      (T := fun y => A y && adjoin B c y) (fun y hy => by
        have base : ∀ y, adjoin (fun x : V k => decide (x = 0)) a y = true → A y = true ∧ B y = true := fun y hy => by
          rcases adj_cases hy with h1 | h1
          · rw [of_decide_eq_true h1]; exact ⟨h.ax.sa.zero, h.ax.sb.zero⟩
          · rw [add_eq_zero.1 (of_decide_eq_true h1)]; exact ⟨h.haA, h.haB⟩
        rcases adj_cases hy with h1 | h1
        · exact and_mk (base y h1).1 (adj_of_mem (base y h1).2)
        · have h2 := base _ h1
          exact and_mk (by rw [← h.ax.sa.add_right hc]; exact h2.1) (by unfold adjoin; rw [h2.2, Bool.or_true]))
    show card (ker l) + 4 ≤ card (fun y => ker l y && !(A y || adjoin B c y)) + card A + 2 * card B
    omega

theorem Grid.mul {l : V k → Bool} (h : Grid S A B l a) : card A * card B = 2 ^ k := by
  have e1 := card_mul h.ax.sa h.ax.sb h.hl.isSub h.ax.la h.ax.lb h.ax.span
  have z : IsSub (fun x : V k => decide (x = 0)) := ⟨decide_eq_true rfl, fun x y hx hy => by
    rw [of_decide_eq_true hx, of_decide_eq_true hy]; exact decide_eq_true (AbelianWalsh.add_zero _)⟩
  have e2 := z.card_adj (v := a) (decide_eq_false h.ha0)
  rw [card_zero, Nat.mul_one] at e2
  have e3 : card (fun y => A y && B y) = 2 := by
    rw [← e2]
    refine card_congr (fun y => Bool.eq_iff_iff.2 ?_)
    unfold adjoin
    rw [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_iff, decide_eq_true_iff]
    constructor
    · intro h1
      rcases h.small y h1.1 h1.2 with h2 | h2
      · exact Or.inl h2
      · exact Or.inr (add_eq_zero.2 h2)
    · rintro (h1 | h1)
      · rw [h1]; exact ⟨h.ax.sa.zero, h.ax.sb.zero⟩
      · rw [add_eq_zero.1 h1]; exact ⟨h.haA, h.haB⟩
  rw [e1, e3, Nat.mul_comm]; exact h.cL

/-- Dimension at least seven, with `A` the longer axis. -/
theorem Grid.large {l : V k → Bool} (h : Grid S A B l a) (hk : 7 ≤ k) (hAB : card B ≤ card A) : False := by
  have hN : 2 ^ 7 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  have cL := h.cL
  have mul := h.mul
  have cA := h.cA
  have A8 : 8 ≤ card A := by
    by_cases h1 : 8 ≤ card A
    · exact h1
    · have : card A * card B ≤ 7 * 7 := Nat.mul_le_mul (by omega) (by omega)
      omega
  have B16 : 16 * card B ≤ 2 ^ k := by
    by_cases h1 : 16 * card B ≤ 2 ^ k
    · exact h1
    exfalso
    have h2 : 16 ≤ card A ∨ card A < 16 := by omega
    rcases h2 with h2 | h2
    · have : 16 * card B ≤ card A * card B := Nat.mul_le_mul_right _ h2
      omega
    · have h3 : k = 7 := by
        by_cases h3 : k = 7
        · exact h3
        · have h4 : 2 ^ 8 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
          have h5 : card A * card B ≤ 15 * 15 := Nat.mul_le_mul (by omega) (by omega)
          omega
      have h4 : 2 ^ k = 128 := by rw [h3]
      rw [h4] at mul h1
      generalize card A = α at *
      generalize card B = β at *
      obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : α = 8 ∨ α = 9 ∨ α = 10 ∨ α = 11 ∨ α = 12 ∨ α = 13 ∨
        α = 14 ∨ α = 15 := by omega
      all_goals omega
  obtain ⟨v, hv⟩ := h.hv
  refine h.star A8 (fun c hc hcA => ?_)
  cases hcB : B c
  · obtain ⟨e1, e2⟩ := h.along hcA hcB
    have get : ∀ y, (!l y && !(A y || adjoin B c y)) = true → l y = false ∧ S y = true ∧ S (y + c) = true := by
      intro y hy
      rw [Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true', Bool.or_eq_false_iff] at hy
      exact ⟨hy.1, e1 y hy.1 hy.2.1 hy.2.2⟩
    have e3 := card_mono (S := fun y => !l y && !(A y || adjoin B c y)) (T := pairsOf S c) (fun y hy => by
      have := (get y hy).2; unfold pairsOf; exact and_mk this.1 this.2)
    obtain ⟨m, w, e, hm, hw, _, g⟩ := h.core.flatShape h.nS hc (Or.inl (by omega))
    have u := lin_unique h.hl hm hv hw (e := false) (f := e)
      (T := fun y => !l y && !(A y || adjoin B c y)) (fun y hy => (get y hy).1)
      (fun y hy => g y (get y hy).2.1 (get y hy).2.2) (by omega)
    intro y h2 h3
    rw [← u.1, g y h2 h3, u.2]
  · exact fun y h2 h3 => ((h.centre hc hcA hcB y).1 ⟨h2, h3⟩).1

/-- A functional constant on the axis outside the centre vanishes on the axis. -/
theorem Axes.vanish (h : Axes L A B) (cB : 4 * card B ≤ card L) {m : V k → Bool} (hm : Lin m)
    {e : Bool} (h1 : ∀ y, A y = true → B y = false → m y = e) : e = false ∧ ∀ y, A y = true → m y = false := by
  have h2 := h.sb.card_pos
  obtain ⟨u, hu, hu'⟩ := exists_mem_not (S := L) (T := B) (by omega)
  have h3 := h.sb.card_adj hu'
  obtain ⟨w, hw, hw'⟩ := exists_mem_not (S := L) (T := adjoin B u) (by omega)
  obtain ⟨p, p', hp, hp', e1⟩ := h.span u hu
  obtain ⟨q, q', hq, hq', e2⟩ := h.span w hw
  have hpB : B p = false := by rw [e1, h.sb.add_right hp'] at hu'; exact hu'
  have w1 := adj_false hw'
  have hqB : B q = false := by have := w1.1; rwa [e2, h.sb.add_right hq'] at this
  have hpq : B (p + q) = false := by
    have := w1.2
    rwa [e1, e2, show q + q' + (p + p') = p + q + (q' + p') by simp only [ac],
      h.sb.add_right (h.sb.add _ _ hq' hp')] at this
  have e0 : e = false := by
    have := h1 _ (h.sa.add _ _ hp hq) hpq
    rw [hm, h1 p hp hpB, h1 q hq hqB, Bool.xor_self] at this; exact this.symm
  refine ⟨e0, fun y hy => ?_⟩
  subst e0
  cases h4 : B y
  · exact h1 y hy h4
  · have := h1 (y + p) (h.sa.add _ _ hy hp) (by rw [h.sb.add_left h4, hpB])
    rwa [hm, h1 p hp hpB, Bool.xor_false] at this

/-- A functional that vanishes on both axes is the one that defines the hyperplane. -/
theorem Grid.onL {l m : V k → Bool} (h : Grid S A B l a) (hm : Lin m) {w : V k} (hw : m w = true)
    (hA : ∀ y, A y = true → m y = false) (hB : ∀ y, B y = true → m y = false) : ∀ y, m y = l y := by
  have cL := h.cL
  have hN := Nat.two_pow_pos k
  obtain ⟨v, hv⟩ := h.hv
  exact (lin_unique h.hl hm hv hw (e := false) (f := false) (T := ker l) (fun y hy => ker_iff.1 hy) (fun y hy => by
    obtain ⟨p, q, hp, hq, rfl⟩ := h.ax.span y hy
    rw [hm, hA p hp, hB q hq]; rfl) (by omega)).1

/-- Dimension six: no point of `S` on the axis `B` outside the centre. -/
theorem Grid.sixAxis {l : V k → Bool} (h : Grid S A B l a) (hk : k = 6) (hA : card A = 8) :
    ∀ p, B p = true → A p = false → S p = false := by
  intro p hp hpA
  cases hpS : S p
  · rfl
  exfalso
  refine h.star (by omega) (fun c hc hcA => ?_)
  cases hcB : B c
  · obtain ⟨m, w, e, hm, hw, hmc, g⟩ := h.core.flatShape h.nS hc (Or.inr hk)
    obtain ⟨e1, _⟩ := h.along hcA hcB
    -- a point of `A` outside the four central cells
    have z1 := card_adjoin_le (adjoin (fun x : V k => decide (x = 0)) a) c
    have z2 := card_adjoin_le (fun x : V k => decide (x = 0)) a
    rw [card_zero] at z2
    obtain ⟨i, hi, hi'⟩ := exists_mem_not (S := A) (T := adjoin (adjoin (fun x => decide (x = 0)) a) c) (by omega)
    have cent : ∀ i, A i = true → adjoin (adjoin (fun x => decide (x = 0)) a) c i = false → adjoin B c i = false := by
      intro i hi hi'
      have i1 := adj_false hi'
      have key : ∀ x, A x = true → adjoin (fun x : V k => decide (x = 0)) a x = false → B x = false := by
        intro x hx hx'
        have x1 := adj_false hx'
        cases h2 : B x
        · rfl
        · rcases h.small x hx h2 with h3 | h3
          · exact (of_decide_eq_false x1.1 h3).elim
          · exact (of_decide_eq_false x1.2 (add_eq_zero.2 h3)).elim
      unfold adjoin
      rw [key i hi i1.1, key _ (h.ax.sa.add _ _ hi hcA) i1.2]; rfl
    have grid : ∀ i, A i = true → adjoin B c i = false → ∀ j, B j = true → A j = false → m (i + j) = e := by
      intro i hi hi' j hj hj'
      have := e1 (i + j) (by rw [h.hl, h.la hi, h.symm.la hj]; rfl) (by rw [h.ax.sa.add_left hi, hj'])
        (by rw [(h.ax.sb.adj c).add_right (adj_of_mem hj), hi'])
      exact g _ this.1 this.2
    have hB0 := (h.ax.symm.vanish h.cA hm (e := e ^^ m i) (fun j hj hj' => by
      have := grid i hi (cent i hi hi') j hj hj'
      rw [hm] at this; rw [← this]; cases m i <;> cases m j <;> rfl)).2
    have pc : S (p + c) = true := ((h.pa _).2 ⟨by rw [h.hl, h.symm.la hp, h.la hcA]; rfl,
      by rw [h.ax.sa.add_right hcA, hpA], by rw [h.ax.sb.add_left hp, hcB]⟩).1
    have e0 : e = false := by rw [← g p hpS pc, hB0 p hp]
    have hA0 : ∀ y, A y = true → m y = false := by
      intro y hy
      cases h2 : adjoin B c y
      · have := grid y hy h2 p hp hpA
        rwa [hm, hB0 p hp, Bool.xor_false, e0] at this
      · rcases adj_cases h2 with h3 | h3
        · exact hB0 y h3
        · have := hB0 _ h3; rwa [hm, hmc, Bool.xor_false] at this
    have u := h.onL hm hw hA0 hB0
    intro y h2 h3
    rw [← u, g y h2 h3, e0]
  · exact fun y h2 h3 => ((h.centre hc hcA hcB y).1 ⟨h2, h3⟩).1

/-- **Dimension six.** -/
theorem Grid.six {l : V k → Bool} (h : Grid S A B l a) (hk : k = 6) : False := by
  have mul := h.mul
  have cL := h.cL
  have cA := h.cA
  have cB := h.cB
  have hN : 2 ^ k = 64 := by rw [hk]
  have hA : card A = 8 := by
    have h1 : card A * card B ≤ card A * 8 := Nat.mul_le_mul_left _ (by omega)
    omega
  have hB : card B = 8 := by rw [hA] at mul; omega
  have sB := h.sixAxis hk hA
  have sA := h.symm.sixAxis hk hB
  -- the complement has no pairs along `a` outside the hyperplane
  obtain ⟨m, w, e, hm, hw, _, g⟩ := h.core.compl.flatShape h.nT h.ha0 (Or.inr hk)
  have g' : ∀ y, S y = false → S (y + a) = false → m y = e := fun y h2 h3 =>
    g y (by unfold comp; rw [h2]; rfl) (by unfold comp; rw [h3]; rfl)
  have vA := h.ax.vanish h.cB hm (e := e) (fun y h1 h2 => g' y (sA y h1 h2)
    (sA _ (h.ax.sa.add _ _ h1 h.haA) (by rw [h.ax.sb.add_right h.haB, h2])))
  have vB := h.ax.symm.vanish h.cA hm (e := e) (fun y h1 h2 => g' y (sB y h1 h2)
    (sB _ (h.ax.sb.add _ _ h1 h.haB) (by rw [h.ax.sa.add_right h.haA, h2])))
  have u := h.onL hm hw vA.2 vB.2
  have cov : ∀ y, l y = true → S y = true ∨ S (y + a) = true := by
    intro y hy
    cases h1 : S y
    · cases h2 : S (y + a)
      · rw [← u, g' y h1 h2, vA.1] at hy; exact Bool.noConfusion hy
      · exact Or.inr rfl
    · exact Or.inl rfl
  obtain ⟨v, hv⟩ := h.hv
  have hla := h.la h.haA
  -- the part outside the hyperplane has sixteen points
  have cO := card_hyp h.hl hv true
  have q1 := card_adjoin_le (fun y => S y && l y) a
  have q2 := card_mono (S := fun y => l y == true) (T := adjoin (fun y => S y && l y) a) (fun y hy => by
    rw [beq_iff_eq] at hy
    show ((S y && l y) || (S (y + a) && l (y + a))) = true
    rw [h.hl, hla, hy]
    rcases cov y hy with h1 | h1 <;> rw [h1]
    · rfl
    · cases S y <;> rfl)
  -- a direction of `A` outside the centre
  obtain ⟨c, hc, hcB⟩ := h.ax.off h.hl.isSub (by omega)
  have hc0 : c ≠ 0 := by rintro rfl; rw [h.ax.sb.zero] at hcB; exact Bool.noConfusion hcB
  have hca : c + a ≠ 0 := fun e => by rw [add_eq_zero.1 e, h.haB] at hcB; exact Bool.noConfusion hcB
  have hcaA := h.ax.sa.add _ _ hc h.haA
  have hcaB : B (c + a) = false := by rw [h.ax.sb.add_right h.haB, hcB]
  -- each direction has twelve pairs in the hyperplane
  have low : ∀ {c}, A c = true → B c = false →
      12 + card (fun y => (S y && l y) && S (y + c)) ≤ card (pairsOf S c) := by
    intro c hc hcB
    obtain ⟨e1, e2⟩ := h.along hc hcB
    have e3 := card_split (pairsOf S c) l
    have e4 := card_mono (S := fun y => !l y && !(A y || adjoin B c y)) (T := fun y => pairsOf S c y && !l y) (fun y hy => by
      rw [Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true', Bool.or_eq_false_iff] at hy
      have := e1 y hy.1 hy.2.1 hy.2.2
      unfold pairsOf; rw [this.1, this.2, hy.1]; rfl)
    have e5 := card_congr (S := fun y => (S y && l y) && S (y + c)) (T := fun y => pairsOf S c y && l y) (fun y => by
      unfold pairsOf; cases S y <;> cases l y <;> cases S (y + c) <;> rfl)
    omega
  have l1 := low hc hcB
  have l2 := low hcaA hcaB
  have l3 := card_union_inter (fun y => (S y && l y) && S (y + c)) (fun y => (S y && l y) && S (y + (c + a)))
  have l4 := card_mono (S := fun y => S y && l y)
    (T := fun y => ((S y && l y) && S (y + c)) || ((S y && l y) && S (y + (c + a)))) (fun y hy => by
      have hly := (Bool.and_eq_true _ _ ▸ hy).2
      show (((S y && l y) && S (y + c)) || ((S y && l y) && S (y + (c + a)))) = true
      rw [hy, ← AbelianWalsh.add_assoc]
      rcases cov (y + c) (by rw [h.hl, hly, h.la hc]; rfl) with h1 | h1 <;> rw [h1]
      · rfl
      · cases S (y + c) <;> rfl)
  have m1 := h.max c hc0
  have m2 := h.max _ hca
  -- the pairs along `a`
  have p1 := card_split (ker l) (fun y => A y || B y)
  have p2 := card_congr (S := fun y => ker l y && !(A y || B y)) (T := pairsOf S a) (fun y => Bool.eq_iff_iff.2 (by
    unfold pairsOf
    rw [Bool.and_eq_true, Bool.and_eq_true, h.pa, ker_iff, Bool.not_eq_true', Bool.or_eq_false_iff]))
  have p3 := card_congr (S := fun y => ker l y && (A y || B y)) (T := fun y => A y || B y) (fun y => Bool.eq_iff_iff.2 (by
    rw [Bool.and_eq_true, Bool.or_eq_true]
    exact ⟨fun h1 => h1.2, fun h1 => ⟨h1.elim (h.ax.la y) (h.ax.lb y), h1⟩⟩))
  have p4 := card_union_inter A B
  have p5 : card (fun y => A y && B y) = 2 := by
    have e1 := card_mul h.ax.sa h.ax.sb h.hl.isSub h.ax.la h.ax.lb h.ax.span
    have e2 : card (ker l) = 32 := by omega
    rw [mul, hN, e2] at e1; omega
  omega

/-! ## The existence of a flat -/

/-- The hypotheses of the classification in dimension at least six. -/
structure Core2 (S : Subset k) : Prop where
  core : Core S
  two : ∀ a v, a ≠ 0 → v ≠ 0 → v ≠ a →
    Shape2 a v (fun y => (S y && S (y + a)) || (S (y + v) && S (y + v + a)))

theorem Core2.flat (h : Core2 S) (hs : 2 ^ k ≤ 2 * card S) (hS : NoFlat S) (hT : NoFlat (comp S)) : False := by
  have hN : 2 ^ 6 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) h.core.hk
  have hq : 2 ^ k = 4 * 2 ^ (k - 2) := by
    have := h.core.hk
    rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_add]; congr 1; omega
  -- a direction with the largest number of pairs
  obtain ⟨a, ha, hmax⟩ := exists_max (fun c => card (pairsOf S c)) (fun c => c ≠ 0) (2 ^ k)
    (fun c _ => card_le _) ⟨find (fun x => !decide (x = 0)), fun e => by
      obtain ⟨x, hx⟩ := exists_not_mem (T := fun x : V k => decide (x = 0)) (by rw [card_zero]; omega)
      have := find_spec (p := fun x : V k => !decide (x = 0)) ⟨x, by rw [hx]; rfl⟩
      rw [e, decide_eq_true (rfl : (0 : V k) = 0)] at this; exact Bool.noConfusion this⟩
  have many : 2 ^ k ≤ 4 * card (pairsOf S a) := by
    have e1 := nsum_card_swap (fun c y => pairsOf S c y)
    have e2 : nsum (fun y => card (fun c => pairsOf S c y)) = card S * card S := by
      rw [← nsum_ite]
      refine nsum_congr (fun y => ?_)
      cases hy : S y
      · rw [ite_eq_right (by simp)]
        rw [card_congr (T := fun _ => false), card_empty]
        exact fun c => by unfold pairsOf; rw [hy]; rfl
      · rw [ite_eq_left rfl, ← card_translate S y]
        exact card_congr (fun c => by unfold pairsOf; rw [hy, AbelianWalsh.add_comm]; rfl)
    have e3 : nsum (fun c => card (pairsOf S c)) ≤
        nsum (fun c : V k => card (pairsOf S a) + (if decide (c = 0) = true then card S else 0)) := by
      refine nsum_le (fun c => ?_)
      by_cases hc : c = 0
      · rw [ite_eq_left (decide_eq_true hc)]
        exact Nat.le_trans (card_mono (T := S) (fun y hy => (Bool.and_eq_true _ _ ▸ hy).1)) (Nat.le_add_left _ _)
      · exact Nat.le_trans (hmax c hc) (Nat.le_add_right _ _)
    rw [nsum_add, nsum_const, nsum_ite, card_zero, Nat.one_mul] at e3
    have e4 : card S * card S ≤ 2 ^ k * card (pairsOf S a) + card S := by
      rw [← e2, ← e1]; exact e3
    by_cases e5 : 2 ^ k ≤ 4 * card (pairsOf S a)
    · exact e5
    exfalso
    generalize 2 ^ (k - 2) = q at *
    rw [hq] at hs e4 e5 hN
    generalize card (pairsOf S a) = p at *
    generalize card S = s at *
    obtain ⟨r, rfl⟩ : ∃ r, s = 2 * q + r := ⟨s - 2 * q, by omega⟩
    have e6 : 4 * q * p ≤ 4 * q * (q - 1) := Nat.mul_le_mul_left _ (by omega)
    obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    rw [Nat.add_sub_cancel] at e6
    have e7 : (2 * (q' + 1) + r) * (2 * (q' + 1) + r) =
        4 * (q' + 1) * q' + 4 * (q' + 1) + 4 * (q' + 1) * r + r * r := by
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.mul_assoc, Nat.mul_left_comm _ 2,
        Nat.mul_comm r q']
      omega
    have e8 : r ≤ 4 * (q' + 1) * r := Nat.le_mul_of_pos_left _ (by omega)
    omega
  obtain ⟨l, v, e, hl, hv, hla, g⟩ := h.core.flatShape hS ha (Or.inl many)
  have hv0 : v ≠ 0 := by rintro rfl; rw [hl.zero] at hv; exact Bool.noConfusion hv
  have hva : v ≠ a := by rintro rfl; rw [hla] at hv; exact Bool.noConfusion hv
  have cL := card_hyp hl hv e
  -- inside the hyperplane the doubled set agrees with the pairs
  have agree : ∀ y, l y = e → ((S y && S (y + a)) || (S (y + v) && S (y + v + a))) = pairsOf S a y := by
    intro y hy
    have h1 : (S (y + v) && S (y + v + a)) = false := by
      cases h1 : (S (y + v) && S (y + v + a))
      · rfl
      · rw [Bool.and_eq_true] at h1
        have := g _ h1.1 h1.2
        rw [hl, hy, hv] at this; cases e <;> exact Bool.noConfusion this
    rw [h1, Bool.or_false]; rfl
  have inP : ∀ y, pairsOf S a y = true → l y = e ∧ S y = true := fun y hy => by
    unfold pairsOf at hy; rw [Bool.and_eq_true] at hy; exact ⟨g y hy.1 hy.2, hy.1⟩
  rcases h.two a v ha hv0 hva with ⟨m, w, f, b, hm, hw, hma, hmv, h1⟩ | ⟨x, A, B, b, hAB, hA, hB, hAv, hBv, h1⟩
  · replace h1 : ∀ y, m y = f → ((S y && S (y + a)) || (S (y + v) && S (y + v + a))) = b := h1
    have hz : l v ≠ m v := by rw [hv, hmv]; exact Bool.noConfusion
    cases b
    · -- the pairs fill the other half of the hyperplane
      obtain ⟨u, u1, u2⟩ : ∃ u, l u = false ∧ m u = true := by
        cases h2 : l w
        · exact ⟨w, h2, hw⟩
        · exact ⟨w + v, by rw [hl, h2, hv]; rfl, by rw [hm, hw, hmv]; rfl⟩
      have c1 := card_translate (fun y => (l y == e) && (m y == f)) u
      have c2 := card_congr (S := fun y => (l (y + u) == e) && (m (y + u) == f))
        (T := fun y => (l y == e) && !(m y == f)) (fun y => by
          rw [hl, hm, u1, u2]; cases l y <;> cases m y <;> cases e <;> cases f <;> rfl)
      have c3 := card_split (fun y => l y == e) (fun y => m y == f)
      have sub : ∀ y, pairsOf S a y = true → ((l y == e) && !(m y == f)) = true := by
        intro y hy
        have h2 := (inP y hy).1
        cases h3 : (m y == f)
        · rw [h2, beq_self_eq_true]; rfl
        · have := h1 y (beq_iff_eq.1 h3)
          rw [agree y h2, hy] at this; exact Bool.noConfusion this
      have h2 : ∀ y, l y = e → m y = (!f) → pairsOf S a y = true := by
        intro y y1 y2
        cases h3 : pairsOf S a y
        · have := card_lt sub (y := y) (by rw [y1, y2]; cases e <;> cases f <;> rfl) h3
          omega
        · rfl
      exact two_lin hl hm hv hw hz e (!f) (fun y y1 y2 => (inP y (h2 y y1 y2)).2) hS
    · exact two_lin hl hm hv hw hz e f (fun y y1 y2 => (inP y (by rw [← agree y y1]; exact h1 y y2)).2) hS
  · replace h1 : ∀ y, vset x A B y = (((S y && S (y + a)) || (S (y + v) && S (y + v + a))) ^^ b) := h1
    cases b
    · -- the doubled set is too large for a V-set
      have h2 := hAB.card_lt x
      have h3 := card_union_disj (S := pairsOf S a) (T := fun y => pairsOf S a (y + v)) (fun y y1 y2 => by
        have := (inP _ y2).1
        rw [hl, (inP y y1).1, hv] at this; cases e <;> exact Bool.noConfusion this)
      rw [card_translate] at h3
      have h4 := card_mono (S := fun y => pairsOf S a y || pairsOf S a (y + v)) (T := vset x A B) (fun y hy => by
        rw [h1, Bool.xor_false]; exact hy)
      omega
    · -- the grid
      obtain ⟨x', x1, x2⟩ : ∃ x', l x' = e ∧ (A (x' + x) = true ∧ B (x' + x) = true) := by
        by_cases h2 : l x = e
        · exact ⟨x, h2, by rw [AbelianWalsh.add_self]; exact ⟨hAB.sa.zero, hAB.sb.zero⟩⟩
        · refine ⟨x + v, ?_, ?_⟩
          · rw [hl, hv]; cases h3 : l x <;> cases e <;> first | rfl | exact (h2 h3).elim
          · rw [show x + v + x = v by simp only [ac]]; exact ⟨hAv, hBv⟩
      have half : ∀ {A : Subset k}, IsSub A → 4 * card A ≤ 2 ^ k → A v = true →
          4 * card (fun y => A y && ker l y) ≤ card (ker l) := by
        intro A hA cA hAv
        have h2 := card_half hl hv hA hAv 0 false
        have h3 := card_congr (S := fun y => A (y + 0) && (l y == false)) (T := fun y => A y && ker l y) (fun y => by
          rw [AbelianWalsh.add_zero]; unfold ker; cases l y <;> rfl)
        have h4 := card_hyp hl hv false
        have h5 := card_congr (S := fun y => l y == false) (T := ker l) (fun y => by unfold ker; cases l y <;> rfl)
        omega
      have tr : ∀ {S : Subset k}, NoFlat S → NoFlat (fun y => S (y + x')) := fun {S} h2 J z hJ cJ => by
        obtain ⟨y, hy, hy'⟩ := h2 J (z + x') hJ cJ
        exact ⟨y, hy, by show S (y + z + x') = false; rw [AbelianWalsh.add_assoc]; exact hy'⟩
      have pr : ∀ c, card (pairsOf (fun y => S (y + x')) c) = card (pairsOf S c) := fun c => by
        rw [← card_translate (pairsOf S c) x']
        exact card_congr (fun y => by
          show (S (y + x') && S (y + c + x')) = (S (y + x') && S (y + x' + c))
          rw [show y + c + x' = y + x' + c by simp only [ac]])
      have G : Grid (fun y => S (y + x')) (fun y => A y && ker l y) (fun y => B y && ker l y) l a := by
        refine ⟨h.core.translate x', tr hS, tr hT, hl, ⟨v, hv⟩,
          ⟨hAB.sa.inter hl.isSub, hAB.sb.inter hl.isSub, fun y hy => (and_iff_mk.1 hy).2,
            fun y hy => (and_iff_mk.1 hy).2, fun y hy => ?_⟩,
          half hAB.sa hAB.ca hAv, half hAB.sb hAB.cb hBv, ha, and_mk hA (ker_iff.2 hla), and_mk hB (ker_iff.2 hla),
          fun y => ?_, fun c hc => by rw [pr, pr]; exact hmax c hc⟩
        · obtain ⟨p, q, hp, hq, e1⟩ := hAB.span y
          have hy' := ker_iff.1 hy
          rw [e1, hl] at hy'
          cases h2 : l p
          · rw [h2, Bool.false_xor] at hy'
            exact ⟨p, q, and_mk hp (ker_iff.2 h2), and_mk hq (ker_iff.2 hy'), e1⟩
          · refine ⟨p + v, q + v, and_mk (hAB.sa.add _ _ hp hAv) (ker_iff.2 (by rw [hl, h2, hv]; rfl)),
              and_mk (hAB.sb.add _ _ hq hBv) (ker_iff.2 ?_), by rw [e1]; simp only [ac]⟩
            rw [h2] at hy'; rw [hl, hv]
            cases h3 : l q
            · rw [h3] at hy'; exact Bool.noConfusion hy'
            · rfl
        · have h2 : (S (y + x') = true ∧ S (y + a + x') = true) ↔ pairsOf S a (y + x') = true := by
            unfold pairsOf; rw [Bool.and_eq_true, show y + a + x' = y + x' + a by simp only [ac]]
          have h3 : vset x A B (y + x') = (A y || B y) := by
            unfold vset; rw [AbelianWalsh.add_assoc, hAB.sa.add_right x2.1, hAB.sb.add_right x2.2]
          have h4 := h1 (y + x')
          rw [h3] at h4
          show (S (y + x') = true ∧ S (y + a + x') = true) ↔ _
          rw [h2]
          constructor
          · intro h5
            show l y = false ∧ (A y && ker l y) = false ∧ (B y && ker l y) = false
            have h6 := (inP _ h5).1
            rw [agree _ h6, h5, Bool.xor_true, Bool.not_true, Bool.or_eq_false_iff] at h4
            have h7 : l y = false := by
              rw [hl, x1] at h6
              cases h8 : l y
              · rfl
              · rw [h8] at h6; cases e <;> exact Bool.noConfusion h6
            rw [h4.1, h4.2]; exact ⟨h7, rfl, rfl⟩
          · rintro ⟨h5, h6, h7⟩
            replace h6 : (A y && ker l y) = false := h6
            replace h7 : (B y && ker l y) = false := h7
            have h8 : l (y + x') = e := by rw [hl, h5, x1, Bool.false_xor]
            have ky := ker_iff.2 h5
            rw [ky, Bool.and_true] at h6 h7
            rw [agree _ h8, h6, h7] at h4
            cases h9 : pairsOf S a (y + x')
            · rw [h9] at h4; exact Bool.noConfusion h4
            · rfl
      have := h.core.hk
      by_cases h6 : k = 6
      · exact G.six h6
      · rcases Nat.le_total (card fun y => B y && ker l y) (card fun y => A y && ker l y) with h7 | h7
        · exact G.large (by omega) h7
        · exact G.symm.large (by omega) h7

end
end AbelianWalsh
