import AbelianWalsh.Flat

/-
Dimension at least six: a set all of whose projections, and whose complement's projections, lie in the
family is in the family or is an exchanged hyperplane.
-/

namespace AbelianWalsh

/-! ## Two coordinate systems -/

/-- Coordinates with first coordinate `l` and first basis vector `v`, where `l v = 1`. -/
def split {k : Nat} (l : V (k + 1) → Bool) (hl : Lin l) (v : V (k + 1)) (hv : l v = true) : LinIso (k + 1) where
  to x := cons (l x) (quo v x)
  inv y := sec v (tail y) + smul (head y ^^ l (sec v (tail y))) v
  map_add x y := by
    have hv0 : v ≠ 0 := by rintro rfl; rw [hl.zero] at hv; exact Bool.noConfusion hv
    rw [hl, quo_add hv0, add_mk]
  inv_to x := by
    have hv0 : v ≠ 0 := by rintro rfl; rw [hl.zero] at hv; exact Bool.noConfusion hv
    show sec v (quo v x) + smul (l x ^^ l (sec v (quo v x))) v = x
    rw [sec_quo hv0]
    have h1 : l (x + smul (piv v x) v) = (l x ^^ piv v x) := by
      rw [hl]; congr 1; unfold smul; cases piv v x
      · exact hl.zero
      · exact hv
    rw [h1, show (l x ^^ (l x ^^ piv v x)) = piv v x by cases l x <;> cases piv v x <;> rfl, add_right_cancel']
  to_inv y := by
    have hv0 : v ≠ 0 := by rintro rfl; rw [hl.zero] at hv; exact Bool.noConfusion hv
    have s1 : ∀ b, l (smul b v) = b := fun b => by
      unfold smul; cases b
      · exact hl.zero
      · exact hv
    have s2 : ∀ b, quo v (smul b v) = 0 := fun b => by
      unfold smul; cases b
      · exact (quo_pull hv0).zero
      · exact quo_self hv0
    show cons (l (sec v (tail y) + _)) (quo v (sec v (tail y) + _)) = y
    rw [hl, s1, quo_add hv0, s2, quo_sec hv0, AbelianWalsh.add_zero]
    conv => rhs; rw [← cons_head_tail y]
    congr 1
    cases head y <;> cases l (sec v (tail y)) <;> rfl

theorem quo_eq_zero {k : Nat} {a : V (k + 1)} (ha : a ≠ 0) {z : V (k + 1)} (h : quo a z = 0) : z = 0 ∨ z = a := by
  have h1 := sec_quo ha z
  rw [h, show sec a (0 : V k) = 0 from (frame_false ha 0).symm.trans (frame a ha).map_zero] at h1
  have h2 := add_eq_zero.1 h1.symm
  unfold smul at h2
  cases h3 : piv a z <;> rw [h3] at h2
  · exact Or.inl h2
  · exact Or.inr h2

/-- An exchanged hyperplane is an excluded set. -/
theorem Exchanged.forbidden {k : Nat} (hk : 2 ≤ k) {S : Subset (k + 1)} (h : Exchanged S) : Forbidden (k + 1) S := by
  obtain ⟨l, p, q, hl, hp, hq, h⟩ := h
  have hv : l (p + q) = true := by rw [hl, hp, hq]; rfl
  have hv0 : p + q ≠ 0 := by intro e; rw [e, hl.zero] at hv; exact Bool.noConfusion hv
  have key := Forbidden.affine (split l hl (p + q) hv) (cons false (quo (p + q) p)) (Forbidden.exchange k hk)
  refine (show S = _ from funext fun y => ?_) ▸ key
  show S y = exchange k (cons (l y) (quo (p + q) y) + cons false (quo (p + q) p))
  rw [add_mk, Bool.xor_false, ← quo_add hv0, h]
  show _ = if l y = true then decide (quo (p + q) (y + p) = 0) else !decide (quo (p + q) (y + p) = 0)
  have z0 : quo (p + q) (0 : V (k + 1)) = 0 := (quo_pull hv0).zero
  cases hy : l y
  · rw [ite_eq_right (by simp), ite_eq_right (by simp)]
    congr 1
    refine decide_eq_decide.2 ⟨fun e => by rw [e, AbelianWalsh.add_self, z0], fun e => ?_⟩
    rcases quo_eq_zero hv0 e with h1 | h1
    · exact add_eq_zero.1 h1
    · have := congrArg l h1
      rw [hl, hy, hp, hv] at this; exact Bool.noConfusion this
  · rw [ite_eq_left rfl, ite_eq_left rfl]
    refine decide_eq_decide.2 ⟨fun e => by rw [e, AbelianWalsh.add_comm q p, quo_self hv0], fun e => ?_⟩
    rcases quo_eq_zero hv0 e with h1 | h1
    · rw [add_eq_zero.1 h1, hp] at hy; exact Bool.noConfusion hy
    · have := congrArg (· + p) h1
      simp only [add_right_cancel'] at this
      rw [this]; simp only [ac]

/-! ## Degenerate sets -/

theorem comp_comp' {k : Nat} (S : Subset k) : comp (comp S) = S := funext fun _ => Bool.not_not _

theorem U.of_comp {k : Nat} {S : Subset k} (h : U k (comp S)) : U k S := comp_comp' S ▸ h.compl

/-- A set that misses a half space is a lower-dimensional set. -/
theorem U.of_hyp {k : Nat} {S : Subset (k + 1)} {l : V (k + 1) → Bool} (hl : Lin l) {v : V (k + 1)}
    (hv : l v = true) {e : Bool} (h : ∀ x, l x = e → S x = false) (hU : U k (proj v S)) : U (k + 1) S := by
  have hv0 : v ≠ 0 := by rintro rfl; rw [hl.zero] at hv; exact Bool.noConfusion hv
  have key := U.affine (split l hl v hv) (cons (!e) 0) hU.ghost
  refine (show S = _ from funext fun y => ?_) ▸ key
  show S y = AbelianWalsh.ghost (proj v S) (cons (l y) (quo v y) + cons (!e) 0)
  rw [add_mk, AbelianWalsh.add_zero]
  show S y = (!(l y ^^ !e) && proj v S (quo v y))
  rw [proj_quo hv0]
  cases h1 : (l y ^^ !e)
  · have h2 : l y = !e := by cases h3 : l y <;> cases e <;> rw [h3] at h1 <;> first | rfl | exact Bool.noConfusion h1
    rw [h (y + v) (by rw [hl, h2, hv]; cases e <;> rfl)]; cases S y <;> rfl
  · have h2 : l y = e := by cases h3 : l y <;> cases e <;> rw [h3] at h1 <;> first | rfl | exact Bool.noConfusion h1
    rw [h y h2]; rfl

/-- A periodic set is a preimage. -/
theorem U.of_period {k : Nat} {S : Subset (k + 1)} {c : V (k + 1)} (hc : c ≠ 0) (h : ∀ x, S x = S (x + c))
    (hU : U k (proj c S)) : U (k + 1) S := by
  have key := U.affine (frame c hc).symm 0 hU.cone
  refine (show S = _ from funext fun y => ?_) ▸ key
  show S y = proj c S (tail (cons (piv c y) (quo c y) + 0))
  rw [AbelianWalsh.add_zero, tail_cons, proj_quo hc, ← h, Bool.or_self]

/-- A V-set without period is a wedge. -/
theorem U.of_vset {k : Nat} {S A B : Subset k} {x : V k} (h : VP A B) (e : ∀ y, S y = vset x A B y)
    (hp : ∀ c, c ≠ 0 → ∃ y, S y ≠ S (y + c)) : U k S := by
  have key := U.affine (LinIso.refl k) x (U.wedge (A := A) (B := B) ⟨h.sa, h.sb, h.span, fun d hA hB => by
    by_cases hd : d = 0
    · exact hd
    · obtain ⟨y, hy⟩ := hp d hd
      refine (hy ?_).elim
      rw [e, e]; unfold vset
      rw [show y + d + x = y + x + d by simp only [ac], h.sa.add_right hA, h.sb.add_right hB]⟩)
  exact (show S = _ from funext fun y => e y) ▸ key

/-! ## Two projections -/

theorem Pull.trans {m n p d d' : Nat} {q : V m → V n} {s : V n → V m} {q' : V n → V p} {s' : V p → V n}
    (h : Pull m n q s d) (h' : Pull n p q' s' d') : Pull m p (fun x => q' (q x)) (fun x => s (s' x)) (d * d') :=
  ⟨fun x y => by rw [h.add, h'.add], fun x => by rw [h.sec, h'.sec], fun S => by
    rw [h.card (fun x => S (q' x)), h'.card, Nat.mul_assoc]⟩

theorem Pull.shape2 {m n d : Nat} {q : V m → V n} {s : V n → V m} (h : Pull m n q s d) {Y : Subset n}
    (hY : Shape 0 Y) {a v : V m} (ha : q a = 0) (hv : q v = 0) : Shape2 a v (fun x => Y (q x)) := by
  have sub : ∀ {A : Subset n}, IsSub A → A (q a) = true ∧ A (q v) = true := fun hA => by
    rw [ha, hv]; exact ⟨hA.zero, hA.zero⟩
  cases hY with
  | flat l w e b hl hw _ h1 =>
    exact Or.inl ⟨fun x => l (q x), s w, e, b, fun x y => by show l (q (x + y)) = _; rw [h.add, hl],
      by show l (q (s w)) = true; rw [h.sec, hw], by show l (q a) = false; rw [ha, hl.zero],
      by show l (q v) = false; rw [hv, hl.zero], fun x hx => h1 _ hx⟩
  | pos x A B h1 _ _ e =>
    exact Or.inr ⟨s x, _, _, false, h.vp h1, (sub h1.sa).1, (sub h1.sb).1, (sub h1.sa).2, (sub h1.sb).2,
      fun y => by rw [h.vset, e, Bool.xor_false]⟩
  | neg x A B h1 _ _ e =>
    exact Or.inr ⟨s x, _, _, true, h.vp h1, (sub h1.sa).1, (sub h1.sb).1, (sub h1.sa).2, (sub h1.sb).2,
      fun y => by rw [h.vset, e, Bool.xor_true]⟩

/-- The hypotheses: one and two projections of `S` lie in the family. -/
structure Closed {k : Nat} (S : Subset (k + 3)) : Prop where
  one : ∀ c, c ≠ 0 → U (k + 2) (proj c S)
  two : ∀ a, a ≠ 0 → ∀ w, w ≠ 0 → U (k + 1) (proj w (comp (proj a (comp S))))

theorem Closed.shape2 {k : Nat} {S : Subset (k + 3)} (h : Closed S) (a v : V (k + 3)) (ha : a ≠ 0) (hv : v ≠ 0)
    (hva : v ≠ a) : Shape2 a v (fun y => (S y && S (y + a)) || (S (y + v) && S (y + v + a))) := by
  have hw : quo a v ≠ 0 := fun e => (quo_eq_zero ha e).elim hv hva
  have key := ((quo_pull ha).trans (quo_pull hw)).shape2 ((h.two a ha _ hw).shape rfl) (a := a) (v := v)
    (by rw [quo_self ha]; exact (quo_pull hw).zero) (quo_self hw)
  suffices e : (fun y => (S y && S (y + a)) || (S (y + v) && S (y + v + a))) =
      fun y => proj (quo a v) (comp (proj a (comp S))) (quo (quo a v) (quo a y)) by rw [e]; exact key
  funext y
  have e1 : ∀ z, comp (proj a (comp S)) (quo a z) = (S z && S (z + a)) := fun z => by
    show (!proj a (comp S) (quo a z)) = _
    rw [proj_quo ha]; unfold comp; cases S z <;> cases S (z + a) <;> rfl
  rw [proj_quo hw, ← quo_add ha, e1, e1]

theorem quarter_of {k : Nat} {S J : Subset k} (h : Core S) (hJ : IsSub J) (cJ : 4 * card J = 2 ^ k)
    (hS : ∀ y, J y = true → S y = true) : Exchanged S := by
  obtain ⟨a, b, ha, hb, hc⟩ := exists_two hJ (Nat.le_of_eq cJ)
  exact Quarter.result ⟨h, hJ, cJ, hS, ha, hb, hc, rfl⟩

/-- **Classification in dimension at least six.** -/
theorem large_dim {k : Nat} (hk : 6 ≤ k + 3) {S : Subset (k + 3)} (h1 : Closed S) (h2 : Closed (comp S))
    (n1 : ¬ Forbidden (k + 3) S) (n2 : ¬ Forbidden (k + 3) (comp S)) : U (k + 3) S := by
  -- constant on a hyperplane
  by_cases d1 : ∃ s v : V (k + 3), ∃ e b : Bool, dot s v = true ∧ ∀ x, dot s x = e → S x = b
  · obtain ⟨s, v, e, b, hv, h⟩ := d1
    have hv0 : v ≠ 0 := by rintro rfl; rw [(lin_dot s).zero] at hv; exact Bool.noConfusion hv
    cases b
    · exact U.of_hyp (lin_dot s) hv h (h1.one v hv0)
    · exact U.of_comp (U.of_hyp (lin_dot s) hv (e := e) (fun x hx => by unfold comp; rw [h x hx]; rfl) (h2.one v hv0))
  -- periodic
  by_cases d2 : ∃ c : V (k + 3), c ≠ 0 ∧ ∀ x, S x = S (x + c)
  · obtain ⟨c, hc, h⟩ := d2
    exact U.of_period hc h (h1.one c hc)
  have good : Good S := by
    refine ⟨fun c hc => U.shape_union hc (h1.one c hc), fun c hc => U.shape_union hc (h2.one c hc), ?_, ?_⟩
    · intro l v e b hl hv
      obtain ⟨s, hs⟩ := hl.exists_dot
      by_cases h3 : ∃ x, l x = e ∧ S x = b
      · exact h3
      · refine (d1 ⟨s, v, e, !b, by rw [← hs]; exact hv, fun x hx => ?_⟩).elim
        have h4 : S x ≠ b := fun h4 => h3 ⟨x, by rw [hs]; exact hx, h4⟩
        cases h5 : S x <;> cases b <;> first | rfl | exact (h4 h5).elim
    · intro c hc
      by_cases h3 : ∃ x, S x ≠ S (x + c)
      · exact h3
      · refine (d2 ⟨c, hc, fun x => ?_⟩).elim
        by_cases h4 : S x = S (x + c)
        · exact h4
        · exact (h3 ⟨x, h4⟩).elim
  -- inside a V-set
  have inV : ∀ {S : Subset (k + 3)}, Good S →
      (∃ x : V (k + 3), ∃ A B : Subset (k + 3), VP A B ∧ ∀ y, S y = true → vset x A B y = true) → U (k + 3) S := by
    rintro S hg ⟨x, A, B, hAB, h⟩
    obtain ⟨x', A', B', h3, h4⟩ := hg.inVSet hk _ x A B hAB h (Nat.le_refl _)
    exact U.of_vset h3 h4 hg.period
  by_cases d3 : ∃ x : V (k + 3), ∃ A B : Subset (k + 3), VP A B ∧ ∀ y, S y = true → vset x A B y = true
  · exact inV good d3
  by_cases d4 : ∃ x : V (k + 3), ∃ A B : Subset (k + 3), VP A B ∧ ∀ y, comp S y = true → vset x A B y = true
  · exact U.of_comp (inV good.compl d4)
  exfalso
  have out : ∀ {T : Subset (k + 3)}, (¬ ∃ x : V (k + 3), ∃ A B : Subset (k + 3), VP A B ∧
      ∀ y, T y = true → vset x A B y = true) → ∀ x A B, VP A B → ∃ y, T y = true ∧ vset x A B y = false := by
    intro T h x A B hAB
    by_cases h3 : ∃ y, T y = true ∧ vset x A B y = false
    · exact h3
    · exact (h ⟨x, A, B, hAB, fun y hy => by
        cases h4 : vset x A B y
        · exact (h3 ⟨y, hy, h4⟩).elim
        · rfl⟩).elim
  have o2 := out d4
  have core : Core S := good.core hk (out d3) (fun x A B hAB => by
    obtain ⟨y, hy, hy'⟩ := o2 x A B hAB
    exact ⟨y, by unfold comp at hy; rwa [Bool.not_eq_true'] at hy, hy'⟩)
  -- a flat of codimension two in either colour gives an excluded set
  have noFlat : ∀ {T : Subset (k + 3)}, Core T → ¬ Forbidden (k + 3) T → NoFlat T := by
    intro T hT hF J x hJ cJ
    by_cases h3 : ∃ y, J y = true ∧ T (y + x) = false
    · exact h3
    · exfalso
      have h4 := quarter_of (hT.translate x) hJ cJ (fun y hy => by
        cases h4 : T (y + x)
        · exact (h3 ⟨y, hy, h4⟩).elim
        · rfl)
      have h5 := Forbidden.affine (LinIso.refl _) x (h4.forbidden (by omega))
      refine hF ((show T = _ from funext fun y => ?_) ▸ h5)
      show T y = T (y + x + x)
      rw [add_right_cancel']
  have f1 := noFlat core n1
  have f2 := noFlat core.compl n2
  have hs := card_compl S
  rcases Nat.le_total (card (fun y => !S y)) (card S) with h3 | h3
  · exact Core2.flat ⟨core, h1.shape2⟩ (by omega) f1 f2
  · exact Core2.flat (S := comp S) ⟨core.compl, h2.shape2⟩ (by
      show 2 ^ (k + 3) ≤ 2 * card (fun y => !S y); omega) f2 (by rw [comp_comp']; exact f1)

end AbelianWalsh
