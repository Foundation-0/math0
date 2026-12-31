import AbelianWalsh.Trio

/-
The remaining case: every part lies in a hyperplane of `J`.  The complement then has no admissible shape.
-/

namespace AbelianWalsh

section
variable {k : Nat} {S J A B X Y Z : Subset k} {a b c : V k}

/-- No point of `J` is missed twice in direction `d`. -/
def NoMiss (J X : Subset k) (d : V k) : Prop :=
  ∀ t, J t = true → X t = false → X (t + d) = false → False

/-- The missed pairs lie in one hyperplane that does not contain `J`. -/
def OnPlane (J X Y Z : Subset k) (d : V k) : Prop :=
  ∃ l v e1 e2 e3, Lin l ∧ J v = true ∧ l v = true ∧
    (∀ t, J t = true → X t = false → X (t + d) = false → l t = e1) ∧
    (∀ t, J t = true → Y t = false → Y (t + d) = false → l t = e2) ∧
    (∀ t, J t = true → Z t = false → Z (t + d) = false → l t = e3)

/-- The missed pairs form a V-set centred in the third coset. -/
def Spec (J X Y Z : Subset k) (d : V k) : Prop :=
  ∃ A B x y z, Axes J A B ∧ 2 * card A ≤ card J ∧ 2 * card B ≤ card J ∧
    J x = true ∧ J y = true ∧ J z = true ∧
    (∀ t, J t = true → ((X t = false ∧ X (t + d) = false) ↔ B (t + x) = true)) ∧
    (∀ t, J t = true → ((Y t = false ∧ Y (t + d) = false) ↔ A (t + y) = true)) ∧
    (∀ t, J t = true → ((Z t = false ∧ Z (t + d) = false) ↔ (A (t + z) = true ∨ B (t + z) = true)))

theorem Quarter.missed (h : Quarter S J a b c) {d s t : V k} (hdJ : J d = true) (ht : J t = true) :
    (piece S J s t = false ∧ piece S J s (t + d) = false) ↔
      (comp S (t + s) = true ∧ comp S (t + s + d) = true) := by
  unfold piece comp
  rw [ht, h.sJ.add _ _ ht hdJ, Bool.true_and, Bool.true_and, Bool.not_eq_true', Bool.not_eq_true',
    show t + s + d = t + d + s by simp only [ac]]

/-- The V-set case with the centre in the third coset. -/
theorem Quarter.spec (h : Quarter S J a b c) {d x : V k} (hdJ : J d = true)
    (hAB : VP A B) (e : ∀ y, (A (y + x) = true ∨ B (y + x) = true) ↔ (comp S y = true ∧ comp S (y + d) = true))
    (hx : J (x + c) = true) : Spec J (piece S J a) (piece S J b) (piece S J c) d := by
  have cab : ∀ t, t + a + b = t + c := fun t => by rw [← h.sum]; simp only [ac]
  -- the axes avoid the third coset
  have no : ∀ w, J (w + c) = true → A w = false ∧ B w = false := by
    intro w hw
    have h1 := h.sJ.add _ _ hw hx
    rw [show w + c + (x + c) = w + x by simp only [ac]] at h1
    have h2 := e (w + x)
    rw [add_right_cancel'] at h2
    cases h3 : A w <;> cases h4 : B w
    · exact ⟨rfl, rfl⟩
    all_goals
      have := (h2.1 (by rw [h3, h4]; simp)).1
      unfold comp at this; rw [h.full _ h1] at this; exact Bool.noConfusion this
  have main : ∀ {A B : Subset k}, VP A B →
      (∀ y, (A (y + x) = true ∨ B (y + x) = true) ↔ (comp S y = true ∧ comp S (y + d) = true)) →
      (∀ w, J (w + c) = true → A w = false ∧ B w = false) →
      (∃ α, A α = true ∧ J (α + a) = true) → (∃ β, B β = true ∧ J (β + b) = true) →
      Spec J (piece S J a) (piece S J b) (piece S J c) d := by
    clear e no hAB
    intro A B hAB e no ⟨α, hα, hαJ⟩ ⟨β, hβ, hβJ⟩
    have noAb : ∀ w, J (w + b) = true → A w = false := by
      intro w hw
      cases h1 : A w
      · rfl
      · have := (no (w + α) (by
          rw [← cab, show w + α + a + b = w + b + (α + a) by simp only [ac]]; exact h.sJ.add _ _ hw hαJ)).1
        rw [hAB.sa.add _ _ h1 hα] at this; exact Bool.noConfusion this
    have noBa : ∀ w, J (w + a) = true → B w = false := by
      intro w hw
      cases h1 : B w
      · rfl
      · have := (no (w + β) (by
          rw [← cab, show w + β + a + b = w + a + (β + b) by simp only [ac]]; exact h.sJ.add _ _ hw hβJ)).2
        rw [hAB.sb.add _ _ h1 hβ] at this; exact Bool.noConfusion this
    have half : ∀ {A : Subset k} {α a : V k}, IsSub A → 4 * card A ≤ 2 ^ k → A α = true → J a = false →
        J (α + a) = true → 2 * card (fun y => A y && J y) ≤ card J := by
      intro A α a hA cA hα ha hαJ
      have h1 : J α = false := by
        cases h1 : J α
        · rfl
        · rw [h.sJ.add_left h1, ha] at hαJ; exact Bool.noConfusion hαJ
      have h2 := (hA.inter h.sJ).card_adj (v := α) (by show (A α && J α) = false; rw [h1, Bool.and_false])
      have h3 : card (adjoin (fun y => A y && J y) α) ≤ card A := card_mono (fun y hy => by
        rcases adj_cases hy with h4 | h4
        · exact (and_iff_mk.1 h4).1
        · have := (and_iff_mk.1 h4).1; rwa [hA.add_right hα] at this)
      have := h.cJ; omega
    -- a flat piece of an axis
    have fl : ∀ {C : Subset k} {t w y : V k}, IsSub C → C t = true → J (w + t) = true → J y = true →
        (C (y + w) = true ↔ (C (y + (w + t)) && J (y + (w + t))) = true) := by
      intro C t w y hC ht h1 h2
      rw [h.sJ.add _ _ h2 h1, Bool.and_true, ← AbelianWalsh.add_assoc, hC.add_right ht]
    have j1 : J (a + x + β) = true := by
      have := h.sJ.add _ _ hx hβJ
      rwa [← cab, show x + a + b + (β + b) = a + x + β by simp only [ac]] at this
    have j2 : J (b + x + α) = true := by
      have := h.sJ.add _ _ hx hαJ
      rwa [← cab, show x + a + b + (α + a) = b + x + α by simp only [ac]] at this
    have j3 : J (c + x + 0) = true := by rw [AbelianWalsh.add_zero, AbelianWalsh.add_comm]; exact hx
    refine ⟨fun y => A y && J y, fun y => B y && J y, a + x + β, b + x + α, c + x + 0,
      ⟨hAB.sa.inter h.sJ, hAB.sb.inter h.sJ, fun y hy => (and_iff_mk.1 hy).2, fun y hy => (and_iff_mk.1 hy).2, ?_⟩,
      half hAB.sa hAB.ca hα h.ha hαJ, half hAB.sb hAB.cb hβ h.hb hβJ, j1, j2, j3, ?_, ?_, ?_⟩
    · intro y hy
      obtain ⟨p, q, hp, hq, e1⟩ := hAB.span y
      have e2 : q = y + p := by rw [e1]; simp only [ac]
      rcases h.cosets p with h1 | h1 | h1 | h1
      · exact ⟨p, q, and_mk hp h1, and_mk hq (by rw [e2]; exact h.sJ.add _ _ hy h1), e1⟩
      · rw [noBa q (by rw [e2, AbelianWalsh.add_assoc]; exact h.sJ.add _ _ hy h1)] at hq; exact Bool.noConfusion hq
      · rw [noAb p h1] at hp; exact Bool.noConfusion hp
      · rw [(no p h1).1] at hp; exact Bool.noConfusion hp
    · intro t ht
      rw [h.missed hdJ ht, ← e, AbelianWalsh.add_assoc t a x, ← fl hAB.sb hβ j1 ht]
      refine ⟨fun h1 => h1.resolve_left (bnt (noAb _ ?_)), Or.inr⟩
      rw [show t + (a + x) + b = t + (x + a + b) by simp only [ac], cab]; exact h.sJ.add _ _ ht hx
    · intro t ht
      rw [h.missed hdJ ht, ← e, AbelianWalsh.add_assoc t b x, ← fl hAB.sa hα j2 ht]
      refine ⟨fun h1 => h1.resolve_right (bnt (noBa _ ?_)), Or.inl⟩
      rw [show t + (b + x) + a = t + (x + a + b) by simp only [ac], cab]; exact h.sJ.add _ _ ht hx
    · intro t ht
      rw [h.missed hdJ ht, ← e, AbelianWalsh.add_assoc t c x, ← fl hAB.sa hAB.sa.zero j3 ht,
        ← fl hAB.sb hAB.sb.zero j3 ht]
  have bca : ∀ t, t + b + c = t + a := fun t => by rw [← h.sum]; simp only [ac]
  have aca : ∀ t, t + a + c = t + b := fun t => by rw [← h.sum]; simp only [ac]
  have leaveA : (∃ α, A α = true ∧ J (α + a) = true) ∨ ∃ β, B β = true ∧ J (β + a) = true := by
    obtain ⟨p, q, hp, hq, e1⟩ := hAB.span a
    have e2 : q = p + a := by rw [e1]; simp only [ac]
    rcases h.cosets p with h1 | h1 | h1 | h1
    · exact Or.inr ⟨q, hq, by rw [e2, add_right_cancel']; exact h1⟩
    · exact Or.inl ⟨p, hp, h1⟩
    · rw [(no q (by rw [e2, aca]; exact h1)).2] at hq; exact Bool.noConfusion hq
    · rw [(no p h1).1] at hp; exact Bool.noConfusion hp
  have leaveB : (∃ α, A α = true ∧ J (α + b) = true) ∨ ∃ β, B β = true ∧ J (β + b) = true := by
    obtain ⟨p, q, hp, hq, e1⟩ := hAB.span b
    have e2 : q = p + b := by rw [e1]; simp only [ac]
    rcases h.cosets p with h1 | h1 | h1 | h1
    · exact Or.inr ⟨q, hq, by rw [e2, add_right_cancel']; exact h1⟩
    · rw [(no q (by rw [e2, bca]; exact h1)).2] at hq; exact Bool.noConfusion hq
    · exact Or.inl ⟨p, hp, h1⟩
    · rw [(no p h1).1] at hp; exact Bool.noConfusion hp
  have both : ∀ {α β : V k}, J (α + a) = true → J (β + b) = true → J (α + β + c) = true := by
    intro α β h1 h2
    rw [← cab, show α + β + a + b = α + a + (β + b) by simp only [ac]]; exact h.sJ.add _ _ h1 h2
  rcases leaveA with ⟨α, h1, h2⟩ | ⟨α, h1, h2⟩ <;> rcases leaveB with ⟨β, h3, h4⟩ | ⟨β, h3, h4⟩
  · have := (no _ (both h2 h4)).1
    rw [hAB.sa.add _ _ h1 h3] at this; exact Bool.noConfusion this
  · exact main hAB e no ⟨α, h1, h2⟩ ⟨β, h3, h4⟩
  · exact main hAB.symm (fun y => by rw [← e, Or.comm]) (fun w hw => (no w hw).symm) ⟨α, h1, h2⟩ ⟨β, h3, h4⟩
  · have := (no _ (both h2 h4)).2
    rw [hAB.sb.add _ _ h1 h3] at this; exact Bool.noConfusion this

/-- **The complement in directions of `J`.** -/
theorem Quarter.anti (h : Quarter S J a b c) {d : V k} (hd : d ≠ 0) (hdJ : J d = true) :
    (OnPlane J (piece S J a) (piece S J b) (piece S J c) d ∨ NoMiss J (piece S J a) d ∨
      NoMiss J (piece S J b) d ∨ NoMiss J (piece S J c) d) ∨
    Spec J (piece S J a) (piece S J b) (piece S J c) d ∨
    Spec J (piece S J b) (piece S J c) (piece S J a) d ∨
    Spec J (piece S J c) (piece S J a) (piece S J b) d := by
  rcases h.core.inter' d hd with ⟨l, v, e, hl, hv, _, h1⟩ | ⟨x, A, B, hAB, _, _, h1⟩
  · refine Or.inl ?_
    have val : ∀ s t, J t = true → piece S J s t = false → piece S J s (t + d) = false → l t = (e ^^ l s) := by
      intro s t ht h2 h3
      have h4 := (h.missed hdJ ht).1 ⟨h2, h3⟩
      have := h1 _ h4.1 h4.2
      rw [hl] at this; rw [← this]; cases l t <;> cases l s <;> rfl
    by_cases h2 : ∃ v', J v' = true ∧ l v' = true
    · obtain ⟨v', h3, h4⟩ := h2
      exact Or.inl ⟨l, v', _, _, _, hl, h3, h4, val a, val b, val c⟩
    · refine Or.inr ?_
      have lJ : ∀ y, J y = true → l y = false := fun y hy => by
        cases h3 : l y
        · rfl
        · exact (h2 ⟨y, hy, h3⟩).elim
      have get : ∀ s, NoMiss J (piece S J s) d ∨ l s = e := by
        intro s
        by_cases h3 : ∃ t, J t = true ∧ piece S J s t = false ∧ piece S J s (t + d) = false
        · obtain ⟨t, h4, h5, h6⟩ := h3
          have := val s t h4 h5 h6
          rw [lJ t h4] at this
          exact Or.inr (by cases h7 : l s <;> cases e <;> rw [h7] at this <;> first | rfl | exact Bool.noConfusion this)
        · exact Or.inl (fun t h4 h5 h6 => h3 ⟨t, h4, h5, h6⟩)
      rcases get a with h3 | h3
      · exact Or.inl h3
      rcases get b with h4 | h4
      · exact Or.inr (Or.inl h4)
      rcases get c with h5 | h5
      · exact Or.inr (Or.inr h5)
      exfalso
      rw [← h.sum, hl, h3, h4, Bool.xor_self] at h5
      subst h5
      have key : ∀ {a}, J (v + a) = true → l a = false → False := fun {a} h2 h3 => by
        have := lJ _ h2; rw [hl, hv, h3] at this; exact Bool.noConfusion this
      rcases h.cosets v with h6 | h6 | h6 | h6
      · rw [lJ v h6] at hv; exact Bool.noConfusion hv
      · exact key h6 h3
      · exact key h6 h4
      · exact key h6 (by rw [← h.sum, hl, h3, h4]; rfl)
  · refine Or.inr ?_
    have e : ∀ y, (A (y + x) = true ∨ B (y + x) = true) ↔ (comp S y = true ∧ comp S (y + d) = true) :=
      fun y => by rw [← h1, vset_iff]
    rcases h.cosets x with h2 | h2 | h2 | h2
    · have := ((e x).1 (Or.inl (by rw [AbelianWalsh.add_self]; exact hAB.sa.zero))).1
      unfold comp at this; rw [h.full x h2] at this; exact Bool.noConfusion this
    · exact Or.inr (Or.inl (h.rot.spec hdJ hAB e h2))
    · exact Or.inr (Or.inr (h.rot.rot.spec hdJ hAB e h2))
    · exact Or.inl (h.spec hdJ hAB e h2)

/-! ## Hyperplanes of `J` -/

/-- An axis that covers the missing half of `J` is the direction of that half. -/
theorem axisKer (hJ : IsSub J) (hB : IsSub B)
    (cB : 2 * card B ≤ card J) {m : V k → Bool} (hm : Lin m) {v x : V k} (hv : J v = true)
    (hmv : m v = true) {e : Bool} (h : ∀ t, J t = true → m t = e → B (t + x) = true) :
    (∀ s, J s = true → (B s = true ↔ m s = false)) ∧ ∀ t, J t = true → (B (t + x) = true ↔ m t = e) := by
  obtain ⟨t0, ht0, hmt⟩ : ∃ t, J t = true ∧ m t = e := by
    cases e
    · exact ⟨0, hJ.zero, hm.zero⟩
    · exact ⟨v, hv, hmv⟩
  have h0 := h t0 ht0 hmt
  have h1 : ∀ s, J s = true → m s = false → B s = true := by
    intro s hs hms
    have := h (s + t0) (hJ.add _ _ hs ht0) (by rw [hm, hms, hmt, Bool.false_xor])
    rwa [AbelianWalsh.add_assoc, hB.add_right h0] at this
  have h2 : ∀ s, J s = true → B s = true → m s = false := by
    intro s hs hBs
    cases h3 : m s
    · rfl
    · exfalso
      have : card J ≤ card B := card_mono (fun y hy => by
        cases h4 : m y
        · exact h1 y hy h4
        · have := h1 (y + s) (hJ.add _ _ hy hs) (by rw [hm, h3, h4]; rfl)
          rwa [hB.add_right hBs] at this)
      have := hJ.card_pos; omega
  refine ⟨fun s hs => ⟨h2 s hs, h1 s hs⟩, fun t ht => ⟨fun h3 => ?_, h t ht⟩⟩
  have h4 := h2 (t + t0) (hJ.add _ _ ht ht0) (by
    have := hB.add _ _ h3 h0; rwa [show t + x + (t0 + x) = t + t0 by simp only [ac]] at this)
  rw [hm, hmt] at h4
  cases h5 : m t <;> cases e <;> rw [h5] at h4 <;> first | rfl | exact Bool.noConfusion h4

/-- `X` in the half `m = e` misses the other half. -/
theorem half_miss {m : V k → Bool} (hm : Lin m) {e : Bool} (hX : ∀ t, X t = true → m t = e) {d t : V k}
    (hd : m d = false) (ht : m t = !e) : X t = false ∧ X (t + d) = false := by
  have key : ∀ {t}, m t = !e → X t = false := fun {t} ht => by
    cases h : X t
    · rfl
    · rw [hX t h] at ht; cases e <;> exact Bool.noConfusion ht
  exact ⟨key ht, key (by rw [hm, hd, ht, Bool.xor_false])⟩

/-- If the missed pairs lie in a hyperplane, it is the one that bounds `X`. -/
theorem planeKer (hJ : IsSub J) {m l : V k → Bool} (hm : Lin m) (hl : Lin l) {e e1 : Bool} {v v' d : V k}
    (hv : J v = true) (hmv : m v = true) (hv' : J v' = true) (hlv : l v' = true) (hd : m d = false)
    (hX : ∀ t, X t = true → m t = e)
    (h : ∀ t, J t = true → X t = false → X (t + d) = false → l t = e1) :
    (∀ s, J s = true → l s = m s) ∧ e1 = !e := by
  have h1 : ∀ t, J t = true → m t = (!e) → l t = e1 := fun t ht h2 =>
    h t ht (half_miss hm hX hd h2).1 (half_miss hm hX hd h2).2
  obtain ⟨t0, ht0, hmt⟩ : ∃ t, J t = true ∧ m t = !e := by
    cases e
    · exact ⟨v, hv, hmv⟩
    · exact ⟨0, hJ.zero, hm.zero⟩
  have h2 : ∀ s, J s = true → m s = false → l s = false := by
    intro s hs hms
    have := h1 (s + t0) (hJ.add _ _ hs ht0) (by rw [hm, hms, hmt, Bool.false_xor])
    rw [hl, h1 t0 ht0 hmt] at this
    cases h3 : l s
    · rfl
    · rw [h3] at this; cases e1 <;> exact Bool.noConfusion this
  have hmv' : m v' = true := by
    cases h3 : m v'
    · rw [h2 v' hv' h3] at hlv; exact Bool.noConfusion hlv
    · rfl
  have h3 : ∀ s, J s = true → l s = m s := by
    intro s hs
    cases h4 : m s
    · exact h2 s hs h4
    · have := h2 (s + v') (hJ.add _ _ hs hv') (by rw [hm, h4, hmv']; rfl)
      rw [hl, hlv] at this
      cases h5 : l s
      · rw [h5] at this; exact Bool.noConfusion this
      · rfl
  exact ⟨h3, by rw [← h1 t0 ht0 hmt, h3 t0 ht0, hmt]⟩

/-- The two axes cannot bound the same hyperplane. -/
theorem Axes.twoKer (h : Axes J A B) {m : V k → Bool} (hm : Lin m) {v : V k}
    (hv : J v = true) (hmv : m v = true) (hA : ∀ s, J s = true → (A s = true ↔ m s = false))
    (hB : ∀ s, J s = true → (B s = true ↔ m s = false)) : False := by
  obtain ⟨p, q, hp, hq, rfl⟩ := h.span v hv
  rw [hm, (hA p (h.la p hp)).1 hp, (hB q (h.lb q hq)).1 hq] at hmv; exact Bool.noConfusion hmv

/-- **The skew case**: the missed pairs of two parts bound different hyperplanes. -/
theorem Trio.skew (h : Trio S J a b c) {m1 m2 : V k → Bool} (hm1 : Lin m1) (hm2 : Lin m2) {v1 v2 : V k}
    (hv1 : J v1 = true) (hv2 : J v2 = true) (mv1 : m1 v1 = true) (mv2 : m2 v2 = true) {e1 e2 : Bool}
    (hX : ∀ t, piece S J a t = true → m1 t = e1) (hY : ∀ t, piece S J b t = true → m2 t = e2)
    {d : V k} (hd : d ≠ 0) (hdJ : J d = true) (d1 : m1 d = false) (d2 : m2 d = false)
    (hs : Spec J (piece S J a) (piece S J b) (piece S J c) d) : False := by
  have JJ := h.size
  -- an exact description of the missed pairs
  have ex : ∀ {B X : Subset k} {m : V k → Bool} {v d x : V k} {e : Bool}, IsSub B → 2 * card B ≤ card J →
      Lin m → J v = true → m v = true → m d = false → (∀ t, X t = true → m t = e) →
      (∀ t, J t = true → ((X t = false ∧ X (t + d) = false) ↔ B (t + x) = true)) →
      (∀ s, J s = true → (B s = true ↔ m s = false)) ∧
        ∀ t, J t = true → m t = e → X t = true ∨ X (t + d) = true := by
    intro B X m v d x e hB cB hm hv hmv hd hX h1
    have h2 := axisKer h.sJ hB cB hm hv hmv (x := x) (e := !e) (fun t ht h2 =>
      (h1 t ht).1 (half_miss hm hX hd h2))
    refine ⟨h2.1, fun t ht h3 => ?_⟩
    cases h4 : X t
    · cases h5 : X (t + d)
      · have := (h2.2 t ht).1 ((h1 t ht).1 ⟨h4, h5⟩)
        rw [h3] at this; cases e <;> exact Bool.noConfusion this
      · exact Or.inr rfl
    · exact Or.inl rfl
  obtain ⟨A, B, x, y, z, hAB, cA, cB, hx, hy, hz, h1, h2, h3⟩ := hs
  obtain ⟨kB, rX⟩ := ex hAB.sb cB hm1 hv1 mv1 d1 hX h1
  obtain ⟨kA, rY⟩ := ex hAB.sa cA hm2 hv2 mv2 d2 hY h2
  -- the third part lies in one coset of the common kernel
  have inZ : ∀ t, piece S J c t = true → m1 (t + z) = true ∧ m2 (t + z) = true := by
    intro t ht
    have htJ := (piece_iff.1 ht).1
    have h4 := h.sJ.add _ _ htJ hz
    have h5 : ¬ (A (t + z) = true ∨ B (t + z) = true) := fun h5 => by
      have := ((h3 t htJ).2 h5).1
      rw [ht] at this; exact Bool.noConfusion this
    rw [kA _ h4, kB _ h4] at h5
    cases h6 : m1 (t + z)
    · exact (h5 (Or.inr h6)).elim
    · cases h7 : m2 (t + z)
      · exact (h5 (Or.inl h7)).elim
      · exact ⟨rfl, rfl⟩
  have flip : ∀ {m : V k → Bool}, Lin m → ∀ t, m (t + z) = true → m t = !m z := fun {m} hm t h4 => by
    rw [hm] at h4
    cases h5 : m t <;> cases h6 : m z <;> rw [h5, h6] at h4 <;> first | rfl | exact Bool.noConfusion h4
  have hZ1 : ∀ t, piece S J c t = true → m1 t = !m1 z := fun t ht => flip hm1 t (inZ t ht).1
  have hZ2 : ∀ t, piece S J c t = true → m2 t = !m2 z := fun t ht => flip hm2 t (inZ t ht).2
  -- every pair of values is taken
  obtain ⟨w1, hw1, w11, w12⟩ : ∃ w, J w = true ∧ m1 w = true ∧ m2 w = false := by
    obtain ⟨p, q, hp, hq, e⟩ := hAB.span v1 hv1
    refine ⟨p, hAB.la p hp, ?_, (kA p (hAB.la p hp)).1 hp⟩
    rw [e, hm1, (kB q (hAB.lb q hq)).1 hq, Bool.xor_false] at mv1; exact mv1
  obtain ⟨w2, hw2, w21, w22⟩ : ∃ w, J w = true ∧ m1 w = false ∧ m2 w = true := by
    obtain ⟨p, q, hp, hq, e⟩ := hAB.span v2 hv2
    refine ⟨q, hAB.lb q hq, (kB q (hAB.lb q hq)).1 hq, ?_⟩
    rw [e, hm2, (kA p (hAB.la p hp)).1 hp, Bool.false_xor] at mv2; exact mv2
  have val : ∀ e f, ∃ t, J t = true ∧ m1 t = e ∧ m2 t = f := by
    intro e f
    cases e <;> cases f
    · exact ⟨0, h.sJ.zero, hm1.zero, hm2.zero⟩
    · exact ⟨w2, hw2, w21, w22⟩
    · exact ⟨w1, hw1, w11, w12⟩
    · exact ⟨w1 + w2, h.sJ.add _ _ hw1 hw2, by rw [hm1, w11, w21]; rfl, by rw [hm2, w12, w22]; rfl⟩
  have missed : ∀ {X : Subset k} {m : V k → Bool} {e : Bool} {v d : V k}, Lin m → J v = true → m v = true →
      m d = false → (∀ t, X t = true → m t = e) → ¬ NoMiss J X d := by
    intro X m e v d hm hv hmv hd hX h4
    cases e
    · exact h4 v hv (half_miss hm hX hd hmv).1 (half_miss hm hX hd hmv).2
    · exact h4 0 h.sJ.zero (half_miss hm hX hd hm.zero).1 (half_miss hm hX hd hm.zero).2
  -- the same rule holds in every direction of the common kernel
  have rule : ∀ d', d' ≠ 0 → J d' = true → m1 d' = false → m2 d' = false →
      (∀ t, J t = true → m1 t = e1 → piece S J a t = true ∨ piece S J a (t + d') = true) ∧
      ∀ t, J t = true → m2 t = e2 → piece S J b t = true ∨ piece S J b (t + d') = true := by
    intro d' h4 h5 h6 h7
    rcases h.anti h4 h5 with (h8 | h8 | h8 | h8) | h8 | h8 | h8
    · obtain ⟨l, v, f1, f2, f3, hl, hv, hlv, g1, g2, _⟩ := h8
      have k1 := (planeKer h.sJ hm1 hl hv1 mv1 hv hlv h6 hX g1).1
      have k2 := (planeKer h.sJ hm2 hl hv2 mv2 hv hlv h7 hY g2).1
      rw [← k1 w1 hw1, k2 w1 hw1, w12] at w11; exact Bool.noConfusion w11
    · exact (missed hm1 hv1 mv1 h6 hX h8).elim
    · exact (missed hm2 hv2 mv2 h7 hY h8).elim
    · exact (missed hm1 hv1 mv1 h6 hZ1 h8).elim
    · obtain ⟨A', B', x', y', z', hAB', cA', cB', _, _, _, g1, g2, _⟩ := h8
      exact ⟨(ex hAB'.sb cB' hm1 hv1 mv1 h6 hX g1).2, (ex hAB'.sa cA' hm2 hv2 mv2 h7 hY g2).2⟩
    · -- then the first part lies in one coset of the common kernel
      exfalso
      obtain ⟨A', B', x', y', z', hAB', cA', cB', _, _, hz', g1, g2, g3⟩ := h8
      have k1 := (ex hAB'.sb cB' hm2 hv2 mv2 h7 hY g1).1
      obtain ⟨t, ht, t1, t2⟩ := val e1 (m2 z')
      have bad : ∀ s, J s = true → m2 s = m2 z' → piece S J a s = false := fun s hs h9 =>
        ((g3 s hs).2 (Or.inr ((k1 _ (h.sJ.add _ _ hs hz')).2 (by rw [hm2, h9, Bool.xor_self])))).1
      rcases rX t ht t1 with h9 | h9
      · rw [bad t ht t2] at h9; exact Bool.noConfusion h9
      · rw [bad _ (h.sJ.add _ _ ht hdJ) (by rw [hm2, t2, d2, Bool.xor_false])] at h9; exact Bool.noConfusion h9
    · exfalso
      obtain ⟨A', B', x', y', z', hAB', cA', cB', _, _, _, g1, g2, _⟩ := h8
      exact hAB'.twoKer hm1 hv1 mv1 (ex hAB'.sa cA' hm1 hv1 mv1 h6 hX g2).1
        (ex hAB'.sb cB' hm1 hv1 mv1 h6 hZ1 g1).1
  -- a second direction in the common kernel
  have ker2 : ∀ {C : Subset k} {m : V k → Bool}, IsSub C → Lin m →
      card C ≤ 2 * card (fun y => C y && !m y) := by
    intro C m hC hm
    by_cases h4 : ∃ v, C v = true ∧ m v = true
    · obtain ⟨v, hv, hmv⟩ := h4
      refine Nat.le_trans (card_mono (T := adjoin (fun y => C y && !m y) v) (fun y hy => ?_)) (card_adjoin_le _ v)
      show ((C y && !m y) || (C (y + v) && !m (y + v))) = true
      rw [hy, hC.add _ _ hy hv, hm, hmv]; cases m y <;> rfl
    · have : card C ≤ card (fun y => C y && !m y) := card_mono (fun y hy => by
        cases h5 : m y
        · rw [hy]; rfl
        · exact (h4 ⟨y, hy, h5⟩).elim)
      omega
  have c1 := ker2 h.sJ hm1
  have c2 := ker2 (C := fun y => J y && !m1 y) (h.sJ.inter hm1.isSub) hm2
  have c3 := card_adjoin_le (fun y : V k => decide (y = 0)) d
  rw [card_zero] at c3
  obtain ⟨d', g1, g2⟩ := exists_mem_not (S := fun y => (J y && !m1 y) && !m2 y)
    (T := adjoin (fun y => decide (y = 0)) d) (by omega)
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true'] at g1
  have g3 := adj_false g2
  have n1 : d' ≠ 0 := of_decide_eq_false g3.1
  have n2 : d' + d ≠ 0 := of_decide_eq_false g3.2
  -- pairs in every coset of the common kernel
  have pr : ∀ (X : Subset k) (P : V k → Prop), (∀ t s, P t → m1 s = false → m2 s = false → P (t + s)) →
      (∀ d', d' ≠ 0 → J d' = true → m1 d' = false → m2 d' = false → ∀ t, J t = true → P t →
        X t = true ∨ X (t + d') = true) → ∀ t, J t = true → P t →
      ∃ t', J t' = true ∧ P t' ∧ m2 t' = m2 t ∧ X t' = true ∧ X (t' + d) = true := by
    intro X P hP hr t ht hPt
    have good : ∀ s, J s = true → P s → m2 s = m2 t → X s = false →
        ∃ t', J t' = true ∧ P t' ∧ m2 t' = m2 t ∧ X t' = true ∧ X (t' + d) = true := by
      intro s hs s1 s2 h4
      refine ⟨s + d', h.sJ.add _ _ hs g1.1.1, hP _ _ s1 g1.1.2 g1.2, by rw [hm2, s2, g1.2, Bool.xor_false], ?_, ?_⟩
      · exact (hr d' n1 g1.1.1 g1.1.2 g1.2 s hs s1).resolve_left (bnt h4)
      · rw [AbelianWalsh.add_assoc]
        exact (hr (d' + d) n2 (h.sJ.add _ _ g1.1.1 hdJ) (by rw [hm1, g1.1.2, d1]; rfl)
          (by rw [hm2, g1.2, d2]; rfl) s hs s1).resolve_left (bnt h4)
    cases h4 : X t
    · exact good t ht hPt rfl h4
    · cases h5 : X (t + d)
      · exact good (t + d) (h.sJ.add _ _ ht hdJ) (hP _ _ hPt d1 d2) (by rw [hm2, d2, Bool.xor_false]) h5
      · exact ⟨t, ht, hPt, rfl, h4, h5⟩
  have prX := pr (piece S J a) (fun t => m1 t = e1) (fun t s h4 h5 _ => by
    show m1 (t + s) = e1; rw [hm1, h4, h5, Bool.xor_false]) (fun d' g1 g2 g3 g4 => (rule d' g1 g2 g3 g4).1)
  have prY := pr (piece S J b) (fun t => m2 t = e2) (fun t s h4 _ h5 => by
    show m2 (t + s) = e2; rw [hm2, h4, h5, Bool.xor_false]) (fun d' g1 g2 g3 g4 => (rule d' g1 g2 g3 g4).2)
  obtain ⟨t1, ht1, a1, b1⟩ := val e1 false
  obtain ⟨t2, ht2, a2, b2⟩ := val e1 true
  obtain ⟨t3, ht3, _, b3⟩ := val e1 e2
  obtain ⟨p1, _, _, q1, p1', p1''⟩ := prX t1 ht1 a1
  obtain ⟨p2, _, _, q2, p2', p2''⟩ := prX t2 ht2 a2
  obtain ⟨p3, _, _, _, p3', p3''⟩ := prY t3 ht3 b3
  obtain ⟨W, w, _, w', hW, _, _, _, _, _, _, f1, _, f3⟩ := h.toQuarter.fat hd hdJ ⟨p3, p3', p3''⟩
    (Or.inr ⟨p1, p1', p1''⟩)
  have f4 := hW.add _ _ ((f1 _).1 ⟨p1', p1''⟩) ((f1 _).1 ⟨p2', p2''⟩)
  have f5 := ((f3 w').2 (by rw [AbelianWalsh.add_self]; exact hW.zero)).1
  have f6 := ((f3 (w' + (p1 + w + (p2 + w)))).2 (by
    rw [show w' + (p1 + w + (p2 + w)) + w' = p1 + w + (p2 + w) by simp only [ac]]; exact f4)).1
  have f7 := hZ2 _ f6
  rw [hm2, hZ2 _ f5, show p1 + w + (p2 + w) = p1 + p2 by simp only [ac], hm2, q1, q2, b1, b2] at f7
  cases h9 : m2 z <;> rw [h9] at f7 <;> exact Bool.noConfusion f7

/-- When all three parts bound the same hyperplane every direction of it has large pairs. -/
theorem Trio.sameHalf (h : Trio S J a b c) {m : V k → Bool} (hm : Lin m) {v : V k} (hv : J v = true)
    (hmv : m v = true) {e1 e2 e3 : Bool} (hX : ∀ t, piece S J a t = true → m t = e1)
    (hY : ∀ t, piece S J b t = true → m t = e2) (hZ : ∀ t, piece S J c t = true → m t = e3) : False := by
  have JJ := h.size
  have missed : ∀ {X : Subset k} {e : Bool} {d : V k}, m d = false → (∀ t, X t = true → m t = e) →
      ¬ NoMiss J X d := by
    intro X e d hd hX h4
    cases e
    · exact h4 v hv (half_miss hm hX hd hmv).1 (half_miss hm hX hd hmv).2
    · exact h4 0 h.sJ.zero (half_miss hm hX hd hm.zero).1 (half_miss hm hX hd hm.zero).2
  have noSpec : ∀ {X Y Z : Subset k} {e e' : Bool} {d : V k}, m d = false → (∀ t, X t = true → m t = e) →
      (∀ t, Y t = true → m t = e') → ¬ Spec J X Y Z d := by
    intro X Y Z e e' d hd hX hY h4
    obtain ⟨A, B, x, y, z, hAB, cA, cB, _, _, _, g1, g2, _⟩ := h4
    exact hAB.twoKer hm hv hmv
      (axisKer h.sJ hAB.sa cA hm hv hmv (x := y) (e := !e') (fun t ht h2 => (g2 t ht).1 (half_miss hm hY hd h2))).1
      (axisKer h.sJ hAB.sb cB hm hv hmv (x := x) (e := !e) (fun t ht h2 => (g1 t ht).1 (half_miss hm hX hd h2))).1
  have rule : ∀ d, d ≠ 0 → J d = true → m d = false →
      (∀ t, J t = true → m t = e1 → piece S J a t = true ∨ piece S J a (t + d) = true) ∧
      (∀ t, J t = true → m t = e2 → piece S J b t = true ∨ piece S J b (t + d) = true) := by
    intro d hd hdJ hmd
    rcases h.anti hd hdJ with (h8 | h8 | h8 | h8) | h8 | h8 | h8
    · obtain ⟨l, v', f1, f2, f3, hl, hv', hlv, g1, g2, _⟩ := h8
      have fin : ∀ {X : Subset k} {e f : Bool}, (∀ t, X t = true → m t = e) →
          (∀ t, J t = true → X t = false → X (t + d) = false → l t = f) →
          ∀ t, J t = true → m t = e → X t = true ∨ X (t + d) = true := by
        intro X e f hX g t ht h9
        have k1 := planeKer h.sJ hm hl hv hmv hv' hlv hmd hX g
        cases h10 : X t
        · cases h11 : X (t + d)
          · have := g t ht h10 h11
            rw [k1.1 t ht, k1.2, h9] at this; cases e <;> exact Bool.noConfusion this
          · exact Or.inr rfl
        · exact Or.inl rfl
      exact ⟨fin hX g1, fin hY g2⟩
    · exact (missed hmd hX h8).elim
    · exact (missed hmd hY h8).elim
    · exact (missed hmd hZ h8).elim
    · exact (noSpec hmd hX hY h8).elim
    · exact (noSpec hmd hY hZ h8).elim
    · exact (noSpec hmd hZ hX h8).elim
  -- a direction, and the size of the half
  have half : ∀ e, 2 * card (fun t => J (t + 0) && (m t == e)) = card J := card_half hm hmv h.sJ hv 0
  obtain ⟨d, hd, hd'⟩ := exists_mem_not (S := fun t => J (t + 0) && (m t == false)) (T := fun t => decide (t = 0))
    (by rw [card_zero]; have := half false; omega)
  rw [Bool.and_eq_true, AbelianWalsh.add_zero, beq_iff_eq] at hd
  have hd0 : d ≠ 0 := of_decide_eq_false hd'
  -- all but two points of the half start a pair
  have big : ∀ {X : Subset k} {e : Bool}, (∀ d, d ≠ 0 → J d = true → m d = false → ∀ t, J t = true → m t = e →
      X t = true ∨ X (t + d) = true) → card J ≤ 2 * card (fun t => X t && X (t + d)) + 4 := by
    intro X e hr
    have key : ∃ s, ∀ t, J t = true → m t = e → (X t = true ∧ X (t + d) = true) ∨ t = s ∨ t = s + d := by
      by_cases h4 : ∃ s, J s = true ∧ m s = e ∧ X s = false
      · obtain ⟨s, hs, hms, hXs⟩ := h4
        have full : ∀ t, J t = true → m t = e → t ≠ s → X t = true := fun t ht hmt hts => by
          have := (hr (s + t) (add_ne_zero (Ne.symm hts)) (h.sJ.add _ _ hs ht)
            (by rw [hm, hms, hmt, Bool.xor_self]) s hs hms).resolve_left (bnt hXs)
          rwa [add_cancel] at this
        refine ⟨s, fun t ht hmt => ?_⟩
        by_cases h5 : t = s
        · exact Or.inr (Or.inl h5)
        by_cases h6 : t = s + d
        · exact Or.inr (Or.inr h6)
        exact Or.inl ⟨full t ht hmt h5, full _ (h.sJ.add _ _ ht hd.1) (by rw [hm, hmt, hd.2, Bool.xor_false])
          (fun e' => h6 (by rw [← e', add_right_cancel']))⟩
      · have full : ∀ t, J t = true → m t = e → X t = true := fun t ht hmt => by
          cases h5 : X t
          · exact (h4 ⟨t, ht, hmt, h5⟩).elim
          · rfl
        exact ⟨0, fun t ht hmt => Or.inl ⟨full t ht hmt, full _ (h.sJ.add _ _ ht hd.1)
          (by rw [hm, hmt, hd.2, Bool.xor_false])⟩⟩
    obtain ⟨s, hs⟩ := key
    have h5 := card_mono (S := fun t => J (t + 0) && (m t == e))
      (T := fun t => (X t && X (t + d)) || adjoin (fun t => decide (t + s = 0)) d t) (fun t ht => by
        rw [Bool.and_eq_true, AbelianWalsh.add_zero, beq_iff_eq] at ht
        unfold adjoin
        rw [Bool.or_eq_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff]
        rcases hs t ht.1 ht.2 with h6 | h6 | h6
        · exact Or.inl h6
        · exact Or.inr (Or.inl (add_eq_zero.2 h6))
        · exact Or.inr (Or.inr (by rw [h6]; simp only [ac])))
    have h6 := card_union_inter (fun t => X t && X (t + d)) (adjoin (fun t => decide (t + s = 0)) d)
    have h7 := card_adjoin_le (fun t => decide (t + s = 0)) d
    rw [card_translate (fun t => decide (t = 0)), card_zero] at h7
    have := half e
    omega
  have bX := big (fun d g1 g2 g3 => (rule d g1 g2 g3).1)
  have bY := big (fun d g1 g2 g3 => (rule d g1 g2 g3).2)
  have get : ∀ {X : Subset k}, 0 < card (fun t => X t && X (t + d)) → ∃ t, X t = true ∧ X (t + d) = true := by
    intro X h4
    obtain ⟨t, ht, _⟩ := exists_mem_not (S := fun t => X t && X (t + d)) (T := fun _ => false)
      (by rw [card_empty]; exact h4)
    exact ⟨t, and_iff_mk.1 ht⟩
  obtain ⟨W, w, _, _, hW, _, _, cW, _, _, _, f1, _⟩ := h.toQuarter.fat hd0 hd.1 (get (by omega))
    (Or.inr (get (by omega)))
  have h4 : card (fun t => piece S J a t && piece S J a (t + d)) = card W := by
    rw [← card_translate W w]
    exact card_congr (fun t => Bool.eq_iff_iff.2 (by rw [Bool.and_eq_true, f1]))
  omega

/-- **All three parts in hyperplanes of `J`** is impossible. -/
theorem Trio.noHalf (h : Trio S J a b c) (h1 : Half J (piece S J a)) (h2 : Half J (piece S J b))
    (h3 : Half J (piece S J c)) : False := by
  have JJ := h.size
  obtain ⟨m1, v1, e1, hm1, hv1, mv1, hX⟩ := h1
  obtain ⟨m2, v2, e2, hm2, hv2, mv2, hY⟩ := h2
  obtain ⟨m3, v3, e3, hm3, hv3, mv3, hZ⟩ := h3
  have inJ : ∀ {s t}, piece S J s t = true → J t = true := fun ht => (piece_iff.1 ht).1
  by_cases same : (∀ s, J s = true → m1 s = m2 s) ∧ ∀ s, J s = true → m1 s = m3 s
  · exact h.sameHalf hm1 hv1 mv1 hX (fun t ht => by rw [same.1 t (inJ ht)]; exact hY t ht)
      (fun t ht => by rw [same.2 t (inJ ht)]; exact hZ t ht)
  have ker2 : ∀ {C : Subset k} {m : V k → Bool}, IsSub C → Lin m →
      card C ≤ 2 * card (fun y => C y && !m y) := by
    intro C m hC hm
    by_cases h4 : ∃ v, C v = true ∧ m v = true
    · obtain ⟨v, hv, hmv⟩ := h4
      refine Nat.le_trans (card_mono (T := adjoin (fun y => C y && !m y) v) (fun y hy => ?_)) (card_adjoin_le _ v)
      show ((C y && !m y) || (C (y + v) && !m (y + v))) = true
      rw [hy, hC.add _ _ hy hv, hm, hmv]; cases m y <;> rfl
    · have : card C ≤ card (fun y => C y && !m y) := card_mono (fun y hy => by
        cases h5 : m y
        · rw [hy]; rfl
        · exact (h4 ⟨y, hy, h5⟩).elim)
      omega
  have c1 := ker2 h.sJ hm1
  have s1 := h.sJ.inter hm1.isSub
  have c2 := ker2 (C := fun y => J y && !m1 y) s1 hm2
  have c3 := ker2 (C := fun y => (J y && !m1 y) && !m2 y) (s1.inter hm2.isSub) hm3
  obtain ⟨d, g, g'⟩ := exists_mem_not (S := fun y => ((J y && !m1 y) && !m2 y) && !m3 y)
    (T := fun y => decide (y = 0)) (by rw [card_zero]; omega)
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true',
    Bool.not_eq_true'] at g
  obtain ⟨⟨⟨hdJ, d1⟩, d2⟩, d3⟩ := g
  have hd : d ≠ 0 := of_decide_eq_false g'
  have missed : ∀ {X : Subset k} {m : V k → Bool} {e : Bool} {v : V k}, Lin m → J v = true → m v = true →
      m d = false → (∀ t, X t = true → m t = e) → ¬ NoMiss J X d := by
    intro X m e v hm hv hmv hd hX h4
    cases e
    · exact h4 v hv (half_miss hm hX hd hmv).1 (half_miss hm hX hd hmv).2
    · exact h4 0 h.sJ.zero (half_miss hm hX hd hm.zero).1 (half_miss hm hX hd hm.zero).2
  rcases h.anti hd hdJ with (h8 | h8 | h8 | h8) | h8 | h8 | h8
  · obtain ⟨l, v, f1, f2, f3, hl, hv, hlv, g1, g2, g3⟩ := h8
    have k1 := (planeKer h.sJ hm1 hl hv1 mv1 hv hlv d1 hX g1).1
    have k2 := (planeKer h.sJ hm2 hl hv2 mv2 hv hlv d2 hY g2).1
    have k3 := (planeKer h.sJ hm3 hl hv3 mv3 hv hlv d3 hZ g3).1
    exact same ⟨fun s hs => by rw [← k1 s hs, k2 s hs], fun s hs => by rw [← k1 s hs, k3 s hs]⟩
  · exact missed hm1 hv1 mv1 d1 hX h8
  · exact missed hm2 hv2 mv2 d2 hY h8
  · exact missed hm3 hv3 mv3 d3 hZ h8
  · exact h.skew hm1 hm2 hv1 hv2 mv1 mv2 hX hY hd hdJ d1 d2 h8
  · exact h.rot.skew hm2 hm3 hv2 hv3 mv2 mv3 hY hZ hd hdJ d2 d3 h8
  · exact h.rot.rot.skew hm3 hm1 hv3 hv1 mv3 mv1 hZ hX hd hdJ d3 d1 h8

/-! ## Conclusion -/

instance (J X : Subset k) : Decidable (Half J X) :=
  if h : ∃ s v e, J v = true ∧ dot s v = true ∧ ∀ y, X y = true → dot s y = e then
    isTrue (by
      obtain ⟨s, v, e, h1, h2, h3⟩ := h
      exact ⟨dot s, v, e, lin_dot s, h1, h2, h3⟩)
  else isFalse (by
    rintro ⟨m, v, e, hm, h1, h2, h3⟩
    obtain ⟨s, hs⟩ := hm.exists_dot
    exact h ⟨s, v, e, h1, by rw [← hs]; exact h2, fun y hy => by rw [← hs]; exact h3 y hy⟩)

theorem Trio.false (h : Trio S J a b c) : False := by
  by_cases h1 : Half J (piece S J a)
  · by_cases h2 : Half J (piece S J b)
    · by_cases h3 : Half J (piece S J c)
      · exact h.noHalf h1 h2 h3
      · exact h.rot.rot.allHalf h3 h1 h2
    · by_cases h3 : Half J (piece S J c)
      · exact h.rot.allHalf h2 h3 h1
      · exact h.rot.oneHalf h2 h3
  · by_cases h2 : Half J (piece S J b)
    · by_cases h3 : Half J (piece S J c)
      · exact h.allHalf h1 h2 h3
      · exact h.rot.rot.oneHalf h3 h1
    · exact h.oneHalf h1 h2

/-- **A flat of codimension two.**  A nondegenerate set with neither colour in a V-set that contains such a
flat is an exchanged hyperplane. -/
theorem Quarter.result (h : Quarter S J a b c) : Exchanged S := by
  have empty : ∀ {a b c : V k}, Quarter S J a b c → (¬ ∃ y, piece S J c y = true) → Exchanged S :=
    fun {a b c} h h1 => h.exchanged (fun y hy => by
      cases h2 : S y
      · rfl
      · exact (h1 ⟨y + c, piece_iff.2 ⟨hy, by rw [add_right_cancel']; exact h2⟩⟩).elim)
  by_cases h1 : ∃ y, piece S J a y = true
  · by_cases h2 : ∃ y, piece S J b y = true
    · by_cases h3 : ∃ y, piece S J c y = true
      · exact (Trio.false ⟨h, h1, h2, h3⟩).elim
      · exact empty h h3
    · exact empty h.rot.rot h2
  · exact empty h.rot h1

end
end AbelianWalsh
