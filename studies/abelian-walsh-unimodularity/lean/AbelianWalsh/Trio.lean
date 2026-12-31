import AbelianWalsh.Cross

/-
No nondegenerate set with neither colour in a V-set contains a flat of codimension two and meets all three
other cosets, `k ≥ 6`.
-/

namespace AbelianWalsh

section
variable {k : Nat} {S J A B X Y Z : Subset k} {a b c : V k}

/-- `J ⊆ S` and all three other cosets meet `S`. -/
structure Trio (S J : Subset k) (a b c : V k) : Prop extends Quarter S J a b c where
  na : ∃ y, piece S J a y = true
  nb : ∃ y, piece S J b y = true
  nc : ∃ y, piece S J c y = true

theorem Trio.swap (h : Trio S J a b c) : Trio S J b a c := ⟨h.toQuarter.swap, h.nb, h.na, h.nc⟩
theorem Trio.rot (h : Trio S J a b c) : Trio S J b c a := ⟨h.toQuarter.rot, h.nb, h.nc, h.na⟩

theorem bnt {b : Bool} (h : b = false) : b ≠ true := by rw [h]; exact Bool.false_ne_true

theorem Axes.mul (h : Axes J A B) (hJ : IsSub J) :
    card A * card B = card J * card (fun y => A y && B y) := card_mul h.sa h.sb hJ h.la h.lb h.span

/-- A point of the first axis outside the second. -/
theorem Axes.off (h : Axes J A B) (hJ : IsSub J) (hB : 2 * card B ≤ card J) :
    ∃ p, A p = true ∧ B p = false := by
  obtain ⟨v, hv, hv'⟩ := exists_mem_not (S := J) (T := B) (by have := hJ.card_pos; omega)
  obtain ⟨p, q, hp, hq, rfl⟩ := h.span v hv
  exact ⟨p, hp, by rwa [h.sb.add_right hq] at hv'⟩

/-- A cross is not a coset of a subspace. -/
theorem Axes.notFlat (h : Axes J A B) (hJ : IsSub J) (hA : 2 * card A ≤ card J) (hB : 2 * card B ≤ card J)
    {W : Subset k} (hW : IsSub W) {t : V k}
    (e : ∀ s, W (s + t) = true ↔ (A s = true ∨ B s = true)) : False := by
  obtain ⟨p, hp, hp'⟩ := h.off hJ hB
  obtain ⟨q, hq, hq'⟩ := h.symm.off hJ hA
  have h0 := (e 0).2 (Or.inl h.sa.zero)
  have h1 := hW.add _ _ (hW.add _ _ ((e p).2 (Or.inl hp)) ((e q).2 (Or.inr hq))) h0
  rw [show p + t + (q + t) + (0 + t) = p + q + t by simp only [ac]] at h1
  rcases (e _).1 h1 with h2 | h2
  · rw [h.sa.add_left hp, hq'] at h2; exact Bool.noConfusion h2
  · rw [h.sb.add_right hq, hp'] at h2; exact Bool.noConfusion h2

/-- A set that contains a coset of each axis does not lie in a hyperplane of `J`. -/
theorem Axes.notHalf (h : Axes J A B) {r r' : V k} (h1 : ∀ s, A s = true → X (r + s) = true)
    (h2 : ∀ s, B s = true → X (r' + s) = true) : ¬ Half J X := by
  rintro ⟨m, v, e, hm, hv, hmv, h3⟩
  have key : ∀ {A : Subset k} {r : V k}, IsSub A → (∀ s, A s = true → X (r + s) = true) →
      ∀ s, A s = true → m s = false := by
    intro A r hA h4 s hs
    have h5 := h3 _ (h4 s hs)
    have h6 := h3 _ (h4 0 hA.zero)
    rw [AbelianWalsh.add_zero] at h6
    rw [hm, h6] at h5; cases h7 : m s
    · rfl
    · rw [h7] at h5; cases e <;> exact Bool.noConfusion h5
  obtain ⟨p, q, hp, hq, rfl⟩ := h.span v hv
  rw [hm, key h.sa h1 p hp, key h.sb h2 q hq] at hmv; exact Bool.noConfusion hmv

/-- Two of the three parts have pairs: the direction is fat. -/
theorem Quarter.fat (h : Quarter S J a b c) {d : V k} (hd : d ≠ 0) (hdJ : J d = true)
    (h1 : ∃ y, piece S J b y = true ∧ piece S J b (y + d) = true)
    (h2 : (∃ y, piece S J c y = true ∧ piece S J c (y + d) = true) ∨
      ∃ y, piece S J a y = true ∧ piece S J a (y + d) = true) :
    Fat J (piece S J a) (piece S J b) (piece S J c) d := by
  obtain ⟨y, hy, hy'⟩ := h1
  rcases h.pairs hd hdJ with (h3 | h3 | h3) | h3
  · exact (h3.2 y hy hy').elim
  · exact (h3.1 y hy hy').elim
  · rcases h2 with ⟨z, hz, hz'⟩ | ⟨z, hz, hz'⟩
    · exact (h3.2 z hz hz').elim
    · exact (h3.1 z hz hz').elim
  · exact h3

/-- Subspaces with a common coset agree. -/
theorem flat_eq {W B : Subset k} (hW : IsSub W) (hB : IsSub B) {x u : V k}
    (e : ∀ t, W (t + x) = true ↔ B (t + u) = true) : ∀ s, W s = B s := by
  intro s
  have h0 := (e u).2 (by rw [AbelianWalsh.add_self]; exact hB.zero)
  have h1 := e (s + u)
  rw [add_right_cancel', AbelianWalsh.add_assoc, hW.add_right h0] at h1
  exact Bool.eq_iff_iff.2 h1

/-- Translating a coset representative inside the coset. -/
theorem rep_eq {W : Subset k} (hW : IsSub W) {q x : V k} (h : W (q + x) = true) (t : V k) :
    W (t + x) = W (t + q) := by
  rw [← hW.add_right h (t + q)]; congr 1; simp only [ac]

/-- A cross with trivial centre: the pairs in a direction of its second axis. -/
theorem Axes.pairs (h : Axes J A B) (h0 : ∀ x, A x = true → B x = true → x = 0) {u d : V k} (hd : d ≠ 0)
    (hdB : B d = true) (hX : ∀ y, X y = true ↔ (A (y + u) = true ∨ B (y + u) = true)) (t : V k) :
    (X t = true ∧ X (t + d) = true) ↔ B (t + u) = true := by
  have e1 : t + d + u = t + u + d := by simp only [ac]
  rw [hX, hX, e1, h.sb.add_right hdB]
  constructor
  · rintro ⟨h1 | h1, h2 | h2⟩
    · rw [h.sa.add_left h1] at h2; exact (hd (h0 d h2 hdB)).elim
    · exact h2
    · exact h1
    · exact h1
  · exact fun h1 => ⟨Or.inr h1, Or.inr h1⟩

/-- **Three translates of one cross** are impossible. -/
theorem Quarter.noThree (h : Quarter S J a b c) (hAB : Axes J A B) (cA : 4 * card A ≤ card J)
    (cB : 4 * card B ≤ card J) {u q r : V k} (hq : J q = true) (hr : J r = true)
    (eX : ∀ y, piece S J a y = true ↔ (A (y + u) = true ∨ B (y + u) = true))
    (eY : ∀ y, piece S J b y = true ↔ (A (y + q) = true ∨ B (y + q) = true))
    (eZ : ∀ y, piece S J c y = true ↔ (A (y + r) = true ∨ B (y + r) = true)) : False := by
  have JJ := h.size
  have at0 : ∀ {X : Subset k} {u s : V k}, (∀ y, X y = true ↔ (A (y + u) = true ∨ B (y + u) = true)) →
      (A s = true ∨ B s = true) → X (u + s) = true := fun {X u s} e hs => by
    rw [e, show u + s + u = s by simp only [ac]]; exact hs
  -- the centre is trivial
  have h0 : ∀ x, A x = true → B x = true → x = 0 := by
    intro x h1 h2
    by_cases hx : x = 0
    · exact hx
    exfalso
    have pr : ∀ {X : Subset k} {u : V k}, (∀ y, X y = true ↔ (A (y + u) = true ∨ B (y + u) = true)) →
        ∃ y, X y = true ∧ X (y + x) = true := fun {X u} e =>
      ⟨u + 0, at0 e (Or.inl hAB.sa.zero), by rw [AbelianWalsh.add_assoc, AbelianWalsh.zero_add]; exact at0 e (Or.inl h1)⟩
    obtain ⟨W, w, _, _, hW, _, _, _, _, _, _, h3, _⟩ := h.fat hx (hAB.la x h1) (pr eY) (Or.inl (pr eZ))
    refine hAB.notFlat h.sJ (by omega) (by omega) hW (t := u + w) (fun s => ?_)
    rw [← AbelianWalsh.add_assoc, ← h3, eX, eX, add_right_cancel', show s + u + x + u = s + x by simp only [ac],
      hAB.sa.add_right h1, hAB.sb.add_right h2, and_self]
  obtain ⟨p, hp, hpB⟩ := hAB.off h.sJ (by omega)
  obtain ⟨s, hs, hsA⟩ := hAB.symm.off h.sJ (by omega)
  -- the two points of the intersection in the mixed direction
  have mix : ∀ t, ((A t = true ∨ B t = true) ∧ (A (t + (p + s)) = true ∨ B (t + (p + s)) = true)) ↔
      (t = p ∨ t = s) := by
    intro t
    constructor
    · rintro ⟨h1 | h1, h2 | h2⟩
      · rw [hAB.sa.add_left h1, hAB.sa.add_left hp, hsA] at h2; exact Bool.noConfusion h2
      · rw [← AbelianWalsh.add_assoc, hAB.sb.add_right hs] at h2
        exact Or.inl (add_eq_zero.1 (h0 _ (hAB.sa.add _ _ h1 hp) h2))
      · rw [show t + (p + s) = t + s + p by simp only [ac], hAB.sa.add_right hp] at h2
        exact Or.inr (add_eq_zero.1 (h0 _ h2 (hAB.sb.add _ _ h1 hs)))
      · rw [hAB.sb.add_left h1, hAB.sb.add_right hs, hpB] at h2; exact Bool.noConfusion h2
    · rintro (h1 | h1) <;> rw [h1]
      · exact ⟨Or.inl hp, Or.inr (by rw [add_cancel]; exact hs)⟩
      · exact ⟨Or.inr hs, Or.inl (by rw [show s + (p + s) = p by simp only [ac]]; exact hp)⟩
  have hps : p ≠ s := by rintro rfl; rw [hp] at hsA; exact Bool.noConfusion hsA
  have pts : ∀ y, (piece S J b y = true ∧ piece S J c (y + (q + r + (p + s))) = true) ↔
      (y + q = p ∨ y + q = s) := by
    intro y
    rw [eY, eZ, show y + (q + r + (p + s)) + r = y + q + (p + s) by simp only [ac], mix]
  have two : card (fun y : V k => decide (y + q = p) || decide (y + q = s)) = 2 := by
    rw [card_union_disj, card_congr (S := fun y => decide (y + q = p)) (T := fun y => decide (y + (q + p) = 0)),
      card_congr (S := fun y => decide (y + q = s)) (T := fun y => decide (y + (q + s) = 0)),
      card_translate (fun y => decide (y = 0)), card_translate (fun y => decide (y = 0)), card_zero]
    · intro y; rw [← AbelianWalsh.add_assoc]; exact decide_eq_decide.2 add_eq_zero.symm
    · intro y; rw [← AbelianWalsh.add_assoc]; exact decide_eq_decide.2 add_eq_zero.symm
    · intro y h1 h2; exact hps ((of_decide_eq_true h1).symm.trans (of_decide_eq_true h2))
  have count : ∀ {C : Subset k} {t : V k}, (∀ y, C (y + t) = true → (y + q = p ∨ y + q = s)) → card C ≤ 2 := by
    intro C t h1
    rw [← two, ← card_translate C t]
    exact card_mono (fun y hy => by
      rw [Bool.or_eq_true, decide_eq_true_iff, decide_eq_true_iff]; exact h1 y hy)
  have cX : ∀ {A' B' : Subset k} {u' : V k}, (∀ y, piece S J a y = true ↔ (A' (y + u') = true ∨ B' (y + u') = true)) →
      card (piece S J a) + card (fun y => A' y && B' y) = card A' + card B' := by
    intro A' B' u' e
    rw [← card_vset u' A' B']; congr 1
    exact card_congr (fun y => Bool.eq_iff_iff.2 (by rw [e, vset_iff]))
  have ps : ∀ y, y = q + p → (piece S J b y = true ∧ piece S J c (y + (q + r + (p + s))) = true) := by
    rintro y rfl; rw [pts]; exact Or.inl (by simp only [ac])
  rcases h.cross ⟨u + 0, at0 eX (Or.inl hAB.sa.zero)⟩ (j := q + r + (p + s))
      (h.sJ.add _ _ (h.sJ.add _ _ hq hr) (h.sJ.add _ _ (hAB.la p hp) (hAB.lb s hs))) ⟨_, ps _ rfl⟩ with h1 | h1 | h1
  · exact hAB.notHalf (fun s hs => at0 eX (Or.inl hs)) (fun s hs => at0 eX (Or.inr hs)) h1
  · obtain ⟨A', B', u', q', h2, h3, _, _, _, h6, h7⟩ := h1
    have h8 := count (C := B') (t := q') (fun y hy => (pts y).1 ((h7 y).2 hy))
    have h9 := cX h6
    have h10 := cX eX
    have h11 := h2.mul h.sJ
    have h12 : 0 < card (fun y => A' y && B' y) := (h2.sa.inter h2.sb).card_pos
    have h13 : 0 < card (fun y => A y && B y) := (hAB.sa.inter hAB.sb).card_pos
    have h14 : card (fun y => A' y && B' y) = 1 := by
      have h15 : card A' * card B' ≤ card A' * 2 := Nat.mul_le_mul_left _ h8
      have h16 : card J * card (fun y => A' y && B' y) ≤ card J * 1 := by omega
      have := Nat.le_of_mul_le_mul_left h16 h.sJ.card_pos
      omega
    rw [h14, Nat.mul_one] at h11
    have h17 : card A' * card B' ≤ card A' * 2 := Nat.mul_le_mul_left _ h8
    have h18 : 1 ≤ card B' := h2.sb.card_pos
    omega
  · obtain ⟨A', B', u', q', h2, _, _, _, _, _, h7⟩ := h1
    have h8 := count (C := A') (t := q') (fun y hy => (pts y).1 ((h7 y).2 (Or.inl hy)))
    have h9 := count (C := B') (t := q') (fun y hy => (pts y).1 ((h7 y).2 (Or.inr hy)))
    have h11 := h2.mul h.sJ
    have h12 : 0 < card (fun y => A' y && B' y) := (h2.sa.inter h2.sb).card_pos
    have h13 := Nat.mul_le_mul h8 h9
    have h14 : card J * 1 ≤ card J * card (fun y => A' y && B' y) := Nat.mul_le_mul_left _ h12
    omega

/-- In a twin configuration the second part is a translate of the cross. -/
theorem Trio.twinExact (h : Trio S J a b c) (hAB : Axes J A B) (cA : 4 * card A ≤ card J)
    (cB : 4 * card B ≤ card J) {u q j : V k} (hu : J u = true) (hq : J q = true) (hj : J j = true)
    (eX : ∀ y, piece S J a y = true ↔ (A (y + u) = true ∨ B (y + u) = true))
    (eQ : ∀ y, (piece S J b y = true ∧ piece S J c (y + j) = true) ↔ (A (y + q) = true ∨ B (y + q) = true)) :
    ∀ y, piece S J b y = true ↔ (A (y + q) = true ∨ B (y + q) = true) := by
  have eZ : ∀ y, (piece S J c y = true ∧ piece S J a (y + (u + q + j)) = true) ↔
      (A (y + (q + j)) = true ∨ B (y + (q + j)) = true) := by
    intro y
    rw [eX, show y + (u + q + j) + u = y + (q + j) by simp only [ac]]
    refine ⟨fun h1 => h1.2, fun h1 => ⟨?_, h1⟩⟩
    have := ((eQ (y + j)).2 (by rw [show y + j + q = y + (q + j) by simp only [ac]]; exact h1)).2
    rwa [add_right_cancel'] at this
  have inY : ∀ {s}, (A s = true ∨ B s = true) → piece S J b (q + s) = true := fun {s} hs =>
    ((eQ (q + s)).2 (by rw [show q + s + q = s by simp only [ac]]; exact hs)).1
  rcases h.toQuarter.rot.cross h.nb (j := u + q + j) (h.sJ.add _ _ (h.sJ.add _ _ hu hq) hj)
      ⟨q + j, (eZ _).2 (Or.inl (by rw [AbelianWalsh.add_self]; exact hAB.sa.zero))⟩ with h1 | h1 | h1
  · exact (hAB.notHalf (fun s hs => inY (Or.inl hs)) (fun s hs => inY (Or.inr hs)) h1).elim
  · obtain ⟨A', B', u', q', h2, _, _, _, _, _, h7⟩ := h1
    refine (hAB.notFlat h.sJ (by omega) (by omega) h2.sb (t := q + j + q') (fun s => ?_)).elim
    rw [← AbelianWalsh.add_assoc, ← h7, eZ, add_right_cancel']
  · obtain ⟨A', B', u', q', h2, _, _, _, _, h6, h7⟩ := h1
    have c1 : card (piece S J b) = card (fun y => A' y || B' y) := by
      rw [← card_translate (fun y => A' y || B' y) u']
      exact card_congr (fun y => Bool.eq_iff_iff.2 (by rw [h6, Bool.or_eq_true]))
    have c2 : card (fun y => A y || B y) = card (fun y => A' y || B' y) := by
      rw [← card_translate (fun y => A' y || B' y) q', ← card_translate (fun y => A y || B y) (q + j)]
      exact card_congr (fun y => Bool.eq_iff_iff.2 (by rw [Bool.or_eq_true, Bool.or_eq_true, ← eZ, h7]))
    have c3 := card_translate (fun y => A y || B y) q
    intro y
    have sub : ∀ y, (A (y + q) || B (y + q)) = true → piece S J b y = true := fun y hy => by
      have := inY (s := y + q) (by rwa [Bool.or_eq_true] at hy)
      rwa [show q + (y + q) = y by simp only [ac]] at this
    refine ⟨fun hy => ?_, fun hy => sub y (by rwa [Bool.or_eq_true])⟩
    cases h8 : (A (y + q) || B (y + q))
    · have := AbelianWalsh.card_lt sub hy h8; omega
    · rwa [Bool.or_eq_true] at h8

theorem Trio.noTwin (h : Trio S J a b c) {j : V k} (hj : J j = true)
    (h1 : Twin J (piece S J a) (piece S J b) (piece S J c) j) : False := by
  obtain ⟨A, B, u, q, hAB, cA, cB, hu, hq, eX, eQ⟩ := h1
  have eY := h.twinExact hAB cA cB hu hq hj eX eQ
  have eZ := h.rot.rot.swap.twinExact hAB cA cB hu (h.sJ.add _ _ hq hj) hj (q := q + j) eX (fun y => by
    have := eQ (y + j)
    rw [add_right_cancel', And.comm, show y + j + q = y + (q + j) by simp only [ac]] at this; exact this)
  exact h.toQuarter.noThree hAB cA cB hq (h.sJ.add _ _ hq hj) eX eY eZ

/-- What a bar gives. -/
structure IsBar (S J : Subset k) (a b c : V k) (A B : Subset k) (u q j : V k) : Prop where
  ax : Axes J A B
  cA : 2 * card A ≤ card J
  cB : 4 * card B ≤ card J
  hu : J u = true
  hq : J q = true
  hj : J j = true
  eX : ∀ y, piece S J a y = true ↔ (A (y + u) = true ∨ B (y + u) = true)
  eQ : ∀ y, (piece S J b y = true ∧ piece S J c (y + j) = true) ↔ B (y + q) = true
  h0 : ∀ x, A x = true → B x = true → x = 0
  pY : ∀ d, d ≠ 0 → B d = true → ∀ t, (piece S J b t = true ∧ piece S J b (t + d) = true) ↔ B (t + q) = true
  mul : card A * card B = card J

theorem Trio.bar (h : Trio S J a b c) (hh : ¬ Half J (piece S J a)) {j : V k} (hj : J j = true)
    (hq : ∃ y, piece S J b y = true ∧ piece S J c (y + j) = true) : ∃ A B u q, IsBar S J a b c A B u q j := by
  have h1 := ((h.toQuarter.cross h.na hj hq).resolve_left hh).resolve_right (h.noTwin hj)
  obtain ⟨A, B, u, q, hAB, cA, cB, hu, hq, eX, eQ⟩ := h1
  have bq : ∀ {s}, B s = true → piece S J b (q + s) = true ∧ piece S J c (q + s + j) = true := fun {s} hs =>
    (eQ _).2 (by rw [show q + s + q = s by simp only [ac]]; exact hs)
  have fatB : ∀ d, d ≠ 0 → B d = true → Fat J (piece S J a) (piece S J b) (piece S J c) d := fun d hd hdB =>
    h.toQuarter.fat hd (hAB.lb d hdB)
      ⟨q + 0, (bq hAB.sb.zero).1, by rw [AbelianWalsh.add_zero]; exact (bq hdB).1⟩
      (Or.inl ⟨q + 0 + j, (bq hAB.sb.zero).2, by
        rw [show q + 0 + j + d = q + d + j by simp only [ac]]; exact (bq hdB).2⟩)
  have h0 : ∀ x, A x = true → B x = true → x = 0 := by
    intro x h1 h2
    by_cases hx : x = 0
    · exact hx
    exfalso
    obtain ⟨W, w, _, _, hW, _, _, _, _, _, _, h3, _⟩ := fatB x hx h2
    refine hAB.notFlat h.sJ (by omega) (by omega) hW (t := u + w) (fun s => ?_)
    rw [← AbelianWalsh.add_assoc, ← h3, eX, eX, add_right_cancel', show s + u + x + u = s + x by simp only [ac],
      hAB.sa.add_right h1, hAB.sb.add_right h2, and_self]
  refine ⟨A, B, u, q, hAB, cA, cB, hu, hq, hj, eX, eQ, h0, fun d hd hdB t => ?_, ?_⟩
  · obtain ⟨W, w, w', _, hW, _, _, _, _, _, _, h3, h4, _⟩ := fatB d hd hdB
    have e := flat_eq hW hAB.sb (fun t => by rw [← h3, hAB.pairs h0 hd hdB eX])
    have h5 : W (q + w') = true := (h4 q).1 (by
      have h6 := (bq hAB.sb.zero).1
      rw [AbelianWalsh.add_zero] at h6
      exact ⟨h6, (bq hdB).1⟩)
    rw [h4, rep_eq hW h5, e]
  · suffices h1 : card (fun y => A y && B y) = 1 by rw [hAB.mul h.sJ, h1, Nat.mul_one]
    rw [← card_zero k]
    refine card_congr (fun x => Bool.eq_iff_iff.2 ?_)
    rw [Bool.and_eq_true, decide_eq_true_iff]
    exact ⟨fun h1 => h0 x h1.1 h1.2, fun h1 => by rw [h1]; exact ⟨hAB.sa.zero, hAB.sb.zero⟩⟩

/-- Some direction is always available. -/
theorem Trio.trigger (h : Trio S J a b c) : ∃ j, J j = true ∧
    ∃ y, piece S J b y = true ∧ piece S J c (y + j) = true := by
  obtain ⟨y, hy⟩ := h.nb
  obtain ⟨z, hz⟩ := h.nc
  exact ⟨y + z, h.sJ.add _ _ (piece_iff.1 hy).1 (piece_iff.1 hz).1, y, hy, by rw [add_cancel]; exact hz⟩

/-- A cross spans: every direction of `J` has a pair in it. -/
theorem Axes.hasPair (h : Axes J A B) {u d : V k} (hd : J d = true)
    (eX : ∀ y, X y = true ↔ (A (y + u) = true ∨ B (y + u) = true)) : ∃ y, X y = true ∧ X (y + d) = true := by
  obtain ⟨p, q, hp, hq, rfl⟩ := h.span d hd
  exact ⟨u + p, (eX _).2 (Or.inl (by rwa [show u + p + u = p by simp only [ac]])), (eX _).2 (Or.inr (by
    rwa [show u + p + (p + q) + u = q by simp only [ac]]))⟩

theorem ne_zero_of (h : 2 ≤ card A) : ∃ d, d ≠ 0 ∧ A d = true := by
  obtain ⟨d, h1, h2⟩ := exists_mem_not (S := A) (T := fun x => decide (x = 0)) (by rw [card_zero]; omega)
  exact ⟨d, of_decide_eq_false h2, h1⟩

/-- **Two crosses** are impossible. -/
theorem Trio.oneHalf (h : Trio S J a b c) (h1 : ¬ Half J (piece S J a)) (h2 : ¬ Half J (piece S J b)) :
    False := by
  have JJ := h.size
  obtain ⟨j, hj, hq⟩ := h.trigger
  obtain ⟨A, B, u, q, bX⟩ := h.bar h1 hj hq
  obtain ⟨j', hj', hq'⟩ := h.rot.trigger
  obtain ⟨A', B', u', q', bY⟩ := h.rot.bar h2 hj' hq'
  have fat : ∀ d, d ≠ 0 → J d = true → Fat J (piece S J a) (piece S J b) (piece S J c) d := fun d hd hdJ =>
    h.toQuarter.fat hd hdJ (bY.ax.hasPair hdJ bY.eX) (Or.inr (bX.ax.hasPair hdJ bX.eX))
  have h0' : ∀ x, B x = true → A x = true → x = 0 := fun x h3 h4 => bX.h0 x h4 h3
  have mul := bX.mul
  have A4 : 4 ≤ card A := by
    have h3 : card B * 4 ≤ card B * card A := by rw [Nat.mul_comm (card B) (card A), mul]; have := bX.cB; omega
    exact Nat.le_of_mul_le_mul_left h3 bX.ax.sb.card_pos
  have B2 : 2 ≤ card B := by
    have h3 : card A * 2 ≤ card A * card B := by rw [mul]; have := bX.cA; omega
    exact Nat.le_of_mul_le_mul_left h3 bX.ax.sa.card_pos
  obtain ⟨a0, ha0, ha0'⟩ := ne_zero_of (A := A) (by omega)
  obtain ⟨b0, hb0, hb0'⟩ := ne_zero_of B2
  have eX' : ∀ y, piece S J a y = true ↔ (B (y + u) = true ∨ A (y + u) = true) := fun y => by
    rw [bX.eX, Or.comm]
  have cA : 4 * card A ≤ card J := by
    obtain ⟨W, w, _, _, hW, _, _, cW, _, _, _, h3, _⟩ := fat a0 ha0 (bX.ax.la _ ha0')
    rw [← card_congr (flat_eq hW bX.ax.sa (fun t => by rw [← h3, bX.ax.symm.pairs h0' ha0 ha0' eX']))]
    exact cW
  -- every other part is a translate of the same cross
  have follow : ∀ {Y : Subset k}, (∀ y, Y y = true → J y = true) →
      (∀ d, d ≠ 0 → J d = true → ∃ W w y, IsSub W ∧ J y = true ∧
        (∀ t, (piece S J a t = true ∧ piece S J a (t + d) = true) ↔ W (t + w) = true) ∧
        ∀ t, (Y t = true ∧ Y (t + d) = true) ↔ W (t + y) = true) →
      ∃ r, J r = true ∧ ∀ y, Y y = true ↔ (A (y + r) = true ∨ B (y + r) = true) := by
    intro Y hY hF
    have onB : ∀ d, d ≠ 0 → B d = true → ∃ y, J y = true ∧
        ∀ t, (Y t = true ∧ Y (t + d) = true) ↔ B (t + y) = true := by
      intro d hd hdB
      obtain ⟨W, w, y, hW, hy, h3, h4⟩ := hF d hd (bX.ax.lb d hdB)
      have e := flat_eq hW bX.ax.sb (fun t => by rw [← h3, bX.ax.pairs bX.h0 hd hdB bX.eX])
      exact ⟨y, hy, fun t => by rw [h4, e]⟩
    have onA : ∀ d, d ≠ 0 → A d = true → ∃ y, J y = true ∧
        ∀ t, (Y t = true ∧ Y (t + d) = true) ↔ A (t + y) = true := by
      intro d hd hdA
      obtain ⟨W, w, y, hW, hy, h3, h4⟩ := hF d hd (bX.ax.la d hdA)
      have e := flat_eq hW bX.ax.sa (fun t => by rw [← h3, bX.ax.symm.pairs h0' hd hdA eX'])
      exact ⟨y, hy, fun t => by rw [h4, e]⟩
    obtain ⟨w1, h1J, h3⟩ := onA a0 ha0 ha0'
    obtain ⟨w2, h2J, h4⟩ := onB b0 hb0 hb0'
    obtain ⟨p, s, hp, hs, e⟩ := bX.ax.span _ (h.sJ.add _ _ h1J h2J)
    have r2 : w1 + p = w2 + s := by
      have : w1 + p + (w2 + s) = 0 := by
        rw [show w1 + p + (w2 + s) = w1 + w2 + (p + s) by simp only [ac], e, AbelianWalsh.add_self]
      exact add_eq_zero.1 this
    have inA : ∀ s, A s = true → Y (w1 + p + s) = true := fun s hs => ((h3 _).2 (by
      rw [show w1 + p + s + w1 = p + s by simp only [ac]]; exact bX.ax.sa.add _ _ hp hs)).1
    have inB : ∀ t, B t = true → Y (w1 + p + t) = true := fun t ht => ((h4 _).2 (by
      rw [r2, show w2 + s + t + w2 = s + t by simp only [ac]]; exact bX.ax.sb.add _ _ hs ht)).1
    have hr := h.sJ.add _ _ h1J (bX.ax.la p hp)
    refine ⟨w1 + p, hr, fun y => ⟨fun hy => ?_, fun hy => ?_⟩⟩
    · obtain ⟨p', s', hp', hs', e'⟩ := bX.ax.span _ (h.sJ.add _ _ (hY y hy) hr)
      by_cases hs0 : s' = 0
      · refine Or.inl ?_; rw [e', hs0, AbelianWalsh.add_zero]; exact hp'
      refine Or.inr ?_
      obtain ⟨w3, _, h5⟩ := onB s' hs0 hs'
      have h6 := (h5 (w1 + p + 0)).1 ⟨inB 0 bX.ax.sb.zero, by
        rw [AbelianWalsh.add_zero]; exact inB s' hs'⟩
      have h7 := (h5 (w1 + p + p')).1 ⟨inA p' hp', by
        rw [AbelianWalsh.add_assoc _ p' s', ← e', show w1 + p + (y + (w1 + p)) = y by simp only [ac]]; exact hy⟩
      have h8 := bX.ax.sb.add _ _ h6 h7
      rw [show w1 + p + 0 + w3 + (w1 + p + p' + w3) = p' by simp only [ac]] at h8
      rw [e']; exact bX.ax.sb.add _ _ h8 hs'
    · rcases hy with hy | hy
      · have := inA _ hy; rwa [show w1 + p + (y + (w1 + p)) = y by simp only [ac]] at this
      · have := inB _ hy; rwa [show w1 + p + (y + (w1 + p)) = y by simp only [ac]] at this
  obtain ⟨q1, hq1, eY⟩ := follow (Y := piece S J b) (fun y hy => (piece_iff.1 hy).1) (fun d hd hdJ => by
    obtain ⟨W, x, y, z, hW, _, _, _, _, hy, _, e1, e2, _⟩ := fat d hd hdJ; exact ⟨W, x, y, hW, hy, e1, e2⟩)
  obtain ⟨q2, hq2, eZ⟩ := follow (Y := piece S J c) (fun y hy => (piece_iff.1 hy).1) (fun d hd hdJ => by
    obtain ⟨W, x, y, z, hW, _, _, _, _, _, hz, e1, _, e3⟩ := fat d hd hdJ; exact ⟨W, x, z, hW, hz, e1, e3⟩)
  exact h.toQuarter.noThree bX.ax cA bX.cB hq1 hq2 bX.eX eY eZ

/-- With one cross the second part is a coset of the bar. -/
theorem Trio.barExact (h : Trio S J a b c) (h1 : ¬ Half J (piece S J a)) (h2 : Half J (piece S J b))
    {A B : Subset k} {u q j : V k} (bX : IsBar S J a b c A B u q j) :
    ∀ y, piece S J b y = true ↔ B (y + q) = true := by
  have JJ := h.size
  have mul := bX.mul
  have h0' : ∀ x, B x = true → A x = true → x = 0 := fun x h3 h4 => bX.h0 x h4 h3
  have eX' : ∀ y, piece S J a y = true ↔ (B (y + u) = true ∨ A (y + u) = true) := fun y => by
    rw [bX.eX, Or.comm]
  have B2 : 2 ≤ card B := by
    have h3 : card A * 2 ≤ card A * card B := by rw [mul]; have := bX.cA; omega
    exact Nat.le_of_mul_le_mul_left h3 bX.ax.sa.card_pos
  have inB : ∀ t, B t = true → piece S J b (q + t) = true ∧ piece S J c (q + t + j) = true := fun t ht =>
    (bX.eQ _).2 (by rwa [show q + t + q = t by simp only [ac]])
  intro y
  refine ⟨fun hy => ?_, fun hy => ((bX.eQ y).2 hy).1⟩
  have hyJ := (piece_iff.1 hy).1
  by_cases cA : 4 * card A ≤ card J
  · -- compare with the bar through `y`
    have z0 := (inB 0 bX.ax.sb.zero).2
    obtain ⟨A2, B2', u2, q2, b2⟩ := h.bar h1 (j := y + (q + 0 + j)) (h.sJ.add _ _ hyJ (piece_iff.1 z0).1)
      ⟨y, hy, by rw [add_cancel]; exact z0⟩
    have hy2 := (b2.eQ y).1 ⟨hy, by rw [add_cancel]; exact z0⟩
    have mul2 := b2.mul
    have B22 : 2 ≤ card B2' := by
      have h3 : card A2 * 2 ≤ card A2 * card B2' := by rw [mul2]; have := b2.cA; omega
      exact Nat.le_of_mul_le_mul_left h3 b2.ax.sa.card_pos
    obtain ⟨d, hd, hd2⟩ := ne_zero_of B22
    obtain ⟨p, s, hp, hs, e⟩ := bX.ax.span d (b2.ax.lb d hd2)
    have P2 := b2.ax.pairs b2.h0 hd hd2 b2.eX
    by_cases hp0 : p = 0
    · -- `d` lies on the bar
      have hdB : B d = true := by rw [e, hp0, AbelianWalsh.zero_add]; exact hs
      have e1 := flat_eq b2.ax.sb bX.ax.sb (fun t => by rw [← P2, bX.ax.pairs bX.h0 hd hdB bX.eX])
      have h3 := (bX.pY d hd hdB y)
      rw [← h3, b2.pY d hd hd2]; exact hy2
    by_cases hs0 : s = 0
    · -- `d` lies on the other axis: the second part contains cosets of both axes
      exfalso
      have hdA : A d = true := by rw [e, hs0, AbelianWalsh.add_zero]; exact hp
      have e1 := flat_eq b2.ax.sb bX.ax.sa (fun t => by rw [← P2, bX.ax.symm.pairs h0' hd hdA eX'])
      refine bX.ax.notHalf (r := q2) (r' := q) (fun s hs => ((b2.eQ _).2 ?_).1) (fun s hs => (inB s hs).1) h2
      rw [show q2 + s + q2 = s by simp only [ac], e1]; exact hs
    · -- a mixed direction has two pairs, so the bar of `y` is too short
      exfalso
      have h3 : card B2' ≤ 2 := by
        rw [← card_translate B2' u2]
        have h4 := card_adjoin_le (fun t => decide (t + (u + p) = 0)) d
        rw [card_translate (fun t => decide (t = 0)), card_zero] at h4
        refine Nat.le_trans (card_mono (fun t ht => ?_)) h4
        obtain ⟨h5, h6⟩ := (P2 t).2 ht
        rw [bX.eX] at h5 h6
        have e2 : t + d + u = t + u + p + s := by rw [e]; simp only [ac]
        rw [e2] at h6
        show (decide (t + (u + p) = 0) || decide (t + d + (u + p) = 0)) = true
        rw [Bool.or_eq_true, decide_eq_true_iff, decide_eq_true_iff]
        rcases h5 with h5 | h5 <;> rcases h6 with h6 | h6
        · rw [bX.ax.sa.add_left (bX.ax.sa.add _ _ h5 hp)] at h6
          exact (hs0 (bX.h0 s h6 hs)).elim
        · rw [bX.ax.sb.add_right hs] at h6
          exact Or.inl (by rw [← AbelianWalsh.add_assoc]; exact bX.h0 _ (bX.ax.sa.add _ _ h5 hp) h6)
        · have h7 : A (t + u + s) = true := by
            rw [show t + u + p + s = t + u + s + p by simp only [ac], bX.ax.sa.add_right hp] at h6; exact h6
          refine Or.inr ?_
          rw [show t + d + (u + p) = t + u + s by rw [e]; simp only [ac]]
          exact bX.h0 _ h7 (bX.ax.sb.add _ _ h5 hs)
        · rw [bX.ax.sb.add_right hs, bX.ax.sb.add_left h5] at h6
          exact (hp0 (bX.h0 p hp h6)).elim
      have h4 : card B2' = 2 := by omega
      rw [h4] at mul2
      have cX : ∀ {A B : Subset k} {u : V k}, (∀ y, piece S J a y = true ↔ (A (y + u) = true ∨ B (y + u) = true)) →
          (∀ x, A x = true → B x = true → x = 0) → IsSub A → IsSub B →
          card (piece S J a) + 1 = card A + card B := by
        intro A B u h5 h6 hA hB
        rw [← card_vset u A B, ← card_zero k]
        congr 1
        · exact card_congr (fun y => Bool.eq_iff_iff.2 (by rw [h5, vset_iff]))
        · refine card_congr (fun x => Bool.eq_iff_iff.2 ?_)
          rw [Bool.and_eq_true, decide_eq_true_iff]
          exact ⟨fun h7 => by rw [h7]; exact ⟨hA.zero, hB.zero⟩, fun h7 => h6 x h7.1 h7.2⟩
      have h5 := cX bX.eX bX.h0 bX.ax.sa bX.ax.sb
      have h6 := cX b2.eX b2.h0 b2.ax.sa b2.ax.sb
      have := bX.cB
      omega
  · -- the long axis has index two: no pairs in its directions
    have hqJ := h.sJ.add _ _ hyJ bX.hq
    obtain ⟨p, s, hp, hs, e⟩ := bX.ax.span _ hqJ
    by_cases hp0 : p = 0
    · rw [e, hp0, AbelianWalsh.zero_add]; exact hs
    exfalso
    have ha := bX.ax.symm.pairs h0' hp0 hp eX'
    have hpJ := bX.ax.la p hp
    have hy' : piece S J b (y + p) = true := by
      have := (inB s hs).1
      rwa [show q + s = y + p by
        rw [← add_eq_zero, show q + s + (y + p) = y + q + (p + s) by simp only [ac], e, AbelianWalsh.add_self]] at this
    obtain ⟨W, w, _, _, hW, _, _, cW, _, _, _, h3, _⟩ := h.toQuarter.fat hp0 hpJ ⟨y, hy, hy'⟩
      (Or.inr (bX.ax.hasPair hpJ bX.eX))
    have := card_congr (flat_eq hW bX.ax.sa (fun t => by rw [← h3, ha]))
    omega

/-- The complement in direction `d`: two nearly empty cosets and a missed pair in the third. -/
theorem Quarter.noSparse (h : Quarter S J a b c) {d : V k} (hd : d ≠ 0) (hdJ : J d = true)
    (hb : 3 * card J ≤ 4 * card (fun t => J t && !(piece S J b t || piece S J b (t + d))))
    (hc : 3 * card J ≤ 4 * card (fun t => J t && !(piece S J c t || piece S J c (t + d))))
    (ha : ∃ t, J t = true ∧ piece S J a t = false ∧ piece S J a (t + d) = false) : False := by
  have JJ := h.size
  have ca := h.sJ.card_adj h.ha
  have hl := lin_of_big (h.sJ.adj a) (by have := h.cJ; have := h.sJ.card_pos; omega)
  have ba : b + a = c := by rw [AbelianWalsh.add_comm]; exact h.sum
  have ca' : c + a = b := by rw [← h.sum]; simp only [ac]
  have lb : (!adjoin J a b) = true := by unfold adjoin; rw [h.hb, ba, h.hc]; rfl
  have lc : (!adjoin J a c) = true := by unfold adjoin; rw [h.hc, ca', h.hb]; rfl
  have lj : ∀ t s, J t = true → (!adjoin J a (t + s)) = (!adjoin J a s) := fun t s ht => by
    rw [(h.sJ.adj a).add_left (adj_of_mem ht)]
  -- the missed pairs in the two cosets
  have out : ∀ {s t}, (J t && !(piece S J s t || piece S J s (t + d))) = true →
      J t = true ∧ comp S (t + s) = true ∧ comp S (t + s + d) = true := by
    intro s t ht
    rw [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff] at ht
    obtain ⟨h1, h2, h3⟩ := ht
    unfold piece at h2 h3
    rw [h1, Bool.true_and] at h2
    rw [h.sJ.add _ _ h1 hdJ, Bool.true_and] at h3
    refine ⟨h1, by unfold comp; rw [h2]; rfl, ?_⟩
    rw [show t + s + d = t + d + s by simp only [ac]]; unfold comp; rw [h3]; rfl
  -- both together
  have big : 3 * 2 ^ k ≤ 8 * card (fun y => (comp S y && comp S (y + d)) && ((!adjoin J a y) == true)) := by
    have e1 := card_translate (fun t => J t && !(piece S J b t || piece S J b (t + d))) b
    have e2 := card_translate (fun t => J t && !(piece S J c t || piece S J c (t + d))) c
    have e3 := card_union_disj
      (S := fun y => J (y + b) && !(piece S J b (y + b) || piece S J b (y + b + d)))
      (T := fun y => J (y + c) && !(piece S J c (y + c) || piece S J c (y + c + d))) (fun y h1 h2 => by
        have := h.sJ.add _ _ (Bool.and_eq_true _ _ ▸ h1).1 (Bool.and_eq_true _ _ ▸ h2).1
        rw [show y + b + (y + c) = b + c by simp only [ac], ← h.sum, show b + (a + b) = a by simp only [ac], h.ha] at this
        exact Bool.noConfusion this)
    have e4 := card_mono (S := fun y => (J (y + b) && !(piece S J b (y + b) || piece S J b (y + b + d))) ||
        (J (y + c) && !(piece S J c (y + c) || piece S J c (y + c + d))))
      (T := fun y => (comp S y && comp S (y + d)) && ((!adjoin J a y) == true)) (fun y hy => by
        have fin : ∀ {s}, (!adjoin J a s) = true →
            (J (y + s) && !(piece S J s (y + s) || piece S J s (y + s + d))) = true →
            ((comp S y && comp S (y + d)) && ((!adjoin J a y) == true)) = true := by
          intro s hs h1
          have h2 := out h1
          rw [add_right_cancel'] at h2
          have := lj (y + s) s h2.1
          rw [add_right_cancel', hs] at this
          rw [h2.2.1, h2.2.2, this]; rfl
        rw [Bool.or_eq_true] at hy
        exact hy.elim (fin lb) (fin lc))
    have := h.cJ
    omega
  rcases h.core.inter' d hd with ⟨l, v, e, hl', hv, _, h1⟩ | ⟨x, A, B, hAB, _, _, h1⟩
  · have h2 := lin_unique hl hl' lb hv (e := true) (f := e)
      (T := fun y => (comp S y && comp S (y + d)) && ((!adjoin J a y) == true))
      (fun y hy => by rw [Bool.and_eq_true, beq_iff_eq] at hy; exact hy.2)
      (fun y hy => by rw [Bool.and_eq_true, Bool.and_eq_true] at hy; exact h1 y hy.1.1 hy.1.2)
      (by have := Nat.two_pow_pos k; omega)
    obtain ⟨t, ht, h3, h4⟩ := ha
    have h5 := out (s := a) (t := t) (by rw [ht, h3, h4]; rfl)
    have h6 := h1 _ h5.2.1 h5.2.2
    rw [h2.1, h2.2, lj t a ht, adj_self h.sJ a] at h6; exact Bool.noConfusion h6
  · have h2 := hAB.card_hyp x hl lb true
    have h3 := card_congr (S := fun y => (comp S y && comp S (y + d)) && ((!adjoin J a y) == true))
      (T := fun y => vset x A B y && ((!adjoin J a y) == true)) (fun y => by
        congr 1; exact Bool.eq_iff_iff.2 (by rw [h1, Bool.and_eq_true]))
    omega

/-- **One cross** is impossible. -/
theorem Trio.allHalf (h : Trio S J a b c) (h1 : ¬ Half J (piece S J a)) (h2 : Half J (piece S J b))
    (h3 : Half J (piece S J c)) : False := by
  have JJ := h.size
  obtain ⟨j, hj, hq⟩ := h.trigger
  obtain ⟨A, B, u, q, bX⟩ := h.bar h1 hj hq
  have eY := h.barExact h1 h2 bX
  have bX' : IsBar S J a c b A B u (q + j) j := by
    have pZ : ∀ y, (piece S J c y = true ∧ piece S J b (y + j) = true) ↔ B (y + (q + j)) = true := fun y => by
      have := bX.eQ (y + j)
      rw [add_right_cancel', And.comm, show y + j + q = y + (q + j) by simp only [ac]] at this; exact this
    have h4 := h.rot.rot.swap
    refine ⟨bX.ax, bX.cA, bX.cB, bX.hu, h.sJ.add _ _ bX.hq hj, hj, bX.eX, pZ, bX.h0, fun d hd hdB t => ?_, bX.mul⟩
    have bq : ∀ {s}, B s = true → piece S J c (q + j + s) = true ∧ piece S J b (q + j + s + j) = true := fun {s} hs =>
      (pZ _).2 (by rwa [show q + j + s + (q + j) = s by simp only [ac]])
    obtain ⟨W, w, w', _, hW, _, _, _, _, _, _, h5, h6, _⟩ := h4.toQuarter.fat hd (bX.ax.lb d hdB)
      ⟨q + j + 0, (bq bX.ax.sb.zero).1, by rw [AbelianWalsh.add_zero]; exact (bq hdB).1⟩
      (Or.inr (bX.ax.hasPair (bX.ax.lb d hdB) bX.eX))
    have e := flat_eq hW bX.ax.sb (fun t => by rw [← h5, bX.ax.pairs bX.h0 hd hdB bX.eX])
    have h7 : W (q + j + w') = true := (h6 (q + j)).1 (by
      have h8 := (bq bX.ax.sb.zero).1
      rw [AbelianWalsh.add_zero] at h8
      exact ⟨h8, (bq hdB).1⟩)
    rw [h6, rep_eq hW h7, e]
  have eZ := h.rot.rot.swap.barExact h1 h3 bX'
  have mul := bX.mul
  have cA := bX.cA
  have cB := bX.cB
  have A4 : 4 ≤ card A := by
    have h3 : card B * 4 ≤ card B * card A := by rw [Nat.mul_comm (card B) (card A), mul]; omega
    exact Nat.le_of_mul_le_mul_left h3 bX.ax.sb.card_pos
  have B2 : 2 ≤ card B := by
    have h3 : card A * 2 ≤ card A * card B := by rw [mul]; omega
    exact Nat.le_of_mul_le_mul_left h3 bX.ax.sa.card_pos
  -- sizes of the missed pairs
  have miss : ∀ (Y : Subset k) (d : V k) (n : Nat), card (fun t => Y t || Y (t + d)) ≤ n →
      card J ≤ card (fun t => J t && !(Y t || Y (t + d))) + n := by
    intro Y d n h4
    have h5 := card_split J (fun t => Y t || Y (t + d))
    have h6 := card_mono (S := fun t => J t && (Y t || Y (t + d))) (T := fun t => Y t || Y (t + d))
      (fun t ht => (Bool.and_eq_true _ _ ▸ ht).2)
    omega
  have cY : ∀ {Y : Subset k} {q : V k}, (∀ y, Y y = true ↔ B (y + q) = true) → card Y = card B := by
    intro Y q e
    rw [← card_translate B q]; exact card_congr (fun y => Bool.eq_iff_iff.2 (e y))
  have un : ∀ (Y : Subset k) (d : V k), card (fun t => Y t || Y (t + d)) ≤ 2 * card Y := fun Y d =>
    card_adjoin_le Y d
  by_cases h8 : 8 * card B ≤ card J
  · obtain ⟨d, hd, hdA⟩ := ne_zero_of (A := A) (by omega)
    have m1 := miss _ d _ (un (piece S J b) d)
    have m2 := miss _ d _ (un (piece S J c) d)
    rw [cY eY] at m1; rw [cY eZ] at m2
    refine h.toQuarter.noSparse hd (bX.ax.la d hdA) (by omega) (by omega) ?_
    have m3 := miss (piece S J a) d (card A + 2 * card B) (by
      have h5 := card_translate (fun y => A y || adjoin B d y) u
      have h6 := card_union_inter A (adjoin B d)
      have h7 := card_adjoin_le B d
      refine Nat.le_trans (card_mono (T := fun y => A (y + u) || adjoin B d (y + u)) (fun y hy => ?_)) (by omega)
      rw [Bool.or_eq_true, bX.eX, bX.eX, show y + d + u = y + u + d by simp only [ac], bX.ax.sa.add_right hdA] at hy
      unfold adjoin
      rw [Bool.or_eq_true, Bool.or_eq_true]
      rcases hy with (h9 | h9) | (h9 | h9)
      · exact Or.inl h9
      · exact Or.inr (Or.inl h9)
      · exact Or.inl h9
      · exact Or.inr (Or.inr h9))
    obtain ⟨t, ht, _⟩ := exists_mem_not (S := fun t => J t && !(piece S J a t || piece S J a (t + d)))
      (T := fun _ => false) (by rw [card_empty]; omega)
    rw [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff] at ht
    exact ⟨t, ht.1, ht.2⟩
  · obtain ⟨d, hd, hdB⟩ := ne_zero_of B2
    have inv : ∀ {Y : Subset k} {q : V k}, (∀ y, Y y = true ↔ B (y + q) = true) →
        card (fun t => Y t || Y (t + d)) ≤ card B := by
      intro Y q e
      rw [← cY e]
      exact card_mono (fun t ht => by
        rw [Bool.or_eq_true, e, e, show t + d + q = t + q + d by simp only [ac], bX.ax.sb.add_right hdB, or_self] at ht
        exact (e t).2 ht)
    have m1 := miss _ d _ (inv eY)
    have m2 := miss _ d _ (inv eZ)
    refine h.toQuarter.noSparse hd (bX.ax.lb d hdB) (by omega) (by omega) ?_
    have m3 := miss (piece S J a) d (2 * card A + card B) (by
      have h5 := card_translate (fun y => adjoin A d y || B y) u
      have h6 := card_union_inter (adjoin A d) B
      have h7 := card_adjoin_le A d
      refine Nat.le_trans (card_mono (T := fun y => adjoin A d (y + u) || B (y + u)) (fun y hy => ?_)) (by omega)
      rw [Bool.or_eq_true, bX.eX, bX.eX, show y + d + u = y + u + d by simp only [ac], bX.ax.sb.add_right hdB] at hy
      unfold adjoin
      rw [Bool.or_eq_true, Bool.or_eq_true]
      rcases hy with (h9 | h9) | (h9 | h9)
      · exact Or.inl (Or.inl h9)
      · exact Or.inr h9
      · exact Or.inl (Or.inr h9)
      · exact Or.inr h9)
    have small : 2 * card A + card B < card J := by
      have A8 : card A < 8 := by
        by_cases h9 : card A < 8
        · exact h9
        · have : 8 * card B ≤ card A * card B := Nat.mul_le_mul_right _ (by omega)
          omega
      generalize card A = α at *
      generalize card B = β at *
      generalize card J = n at *
      obtain rfl | rfl | rfl | rfl : α = 4 ∨ α = 5 ∨ α = 6 ∨ α = 7 := by omega
      all_goals omega
    obtain ⟨t, ht, _⟩ := exists_mem_not (S := fun t => J t && !(piece S J a t || piece S J a (t + d)))
      (T := fun _ => false) (by rw [card_empty]; omega)
    rw [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff] at ht
    exact ⟨t, ht.1, ht.2⟩

end
end AbelianWalsh
