import AbelianWalsh.Linear

/-
The Missing-Point Lemma for the five-rule family `U`, in all dimensions, with no finite check.
-/

namespace AbelianWalsh

/-! ## Counting helpers -/

theorem card_single_zero (k : Nat) : card (fun x : V k => decide (x = 0)) = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [card_succ]
    have h0 : ∀ x : V k, decide (cons false x = 0) = decide (x = 0) := fun x =>
      decide_eq_decide.2 ⟨fun h => congrArg tail h, fun h => by rw [h]; rfl⟩
    have h1 : ∀ x : V k, decide (cons true x = 0) = false := fun x =>
      decide_eq_false (fun h => Bool.noConfusion (congrArg head h : true = false))
    rw [card_congr h0, card_congr h1, ih, card_empty]

theorem card_single {k : Nat} (a : V k) : card (fun x => decide (x = a)) = 1 := by
  have h : ∀ x : V k, decide (x = a) = decide (x + a = 0) := fun x =>
    decide_eq_decide.2 add_eq_zero.symm
  rw [card_congr h, card_translate (fun x => decide (x = 0)) a, card_single_zero]

/-- A linear automorphism preserves sizes. -/
theorem card_perm {k : Nat} (f : LinIso k) (S : Subset k) : card (fun x => S (f.to x)) = card S := by
  have h := nsum_card_swap (fun x y : V k => decide (y = f.to x) && S y)
  have h1 : ∀ x : V k, card (fun y => decide (y = f.to x) && S y) = (S (f.to x)).toNat := by
    intro x
    cases hS : S (f.to x)
    · refine (card_congr (T := fun _ => false) (fun y => ?_)).trans (card_empty k)
      by_cases e : y = f.to x
      · rw [e, hS, Bool.and_false]
      · rw [decide_eq_false e, Bool.false_and]
    · refine (card_congr (T := fun y => decide (y = f.to x)) (fun y => ?_)).trans (card_single _)
      by_cases e : y = f.to x
      · rw [e, hS, Bool.and_true]
      · rw [decide_eq_false e, Bool.false_and]
  have h2 : ∀ y : V k, card (fun x => decide (y = f.to x) && S y) = if S y = true then 1 else 0 := by
    intro y
    cases hS : S y
    · rw [card_congr (T := fun _ => false) (fun x => Bool.and_false _), card_empty]
      rfl
    · refine (card_congr (T := fun x => decide (x = f.inv y)) (fun x => ?_)).trans (card_single _)
      rw [Bool.and_true]
      exact decide_eq_decide.2 ⟨fun e => by rw [e, f.inv_to], fun e => by rw [e, f.to_inv]⟩
  rw [nsum_congr h1, nsum_congr h2, nsum_ite, Nat.mul_one, ← card_eq_nsum] at h
  exact h

/-- A set with a nonzero period has even size. -/
theorem even_of_period {k : Nat} (S : Subset k) (t : V k) (ht : t ≠ 0) (h : ∀ x, S (x + t) = S x) :
    card S % 2 = 0 := by
  obtain ⟨s, hs⟩ := exists_dot_true ht
  have hts : dot s t = true := by rw [dot_comm]; exact hs
  have h1 := card_split S (dot s)
  have h2 : card (fun x => S x && !dot s x) = card (fun x => S x && dot s x) := by
    rw [← card_translate (fun x => S x && dot s x) t]
    refine card_congr (fun x => ?_)
    rw [h, dot_add_right, hts, Bool.xor_true]
  omega

/-- Sizes of two complementary subspaces multiply to the size of the space. -/
theorem Complementary.card_mul {k : Nat} {A B : Subset k} (hc : Complementary A B) :
    card A * card B = 2 ^ k := by
  have h := nsum_card_swap (fun a x : V k => A a && B (x + a))
  have h1 : ∀ a : V k, card (fun x => A a && B (x + a)) = if A a = true then card B else 0 := by
    intro a
    cases hA : A a
    · exact (card_congr (T := fun _ => false) (fun _ => Bool.false_and _)).trans (card_empty k)
    · exact (card_congr (T := fun x => B (x + a)) (fun _ => Bool.true_and _)).trans
        (card_translate B a)
  have h2 : ∀ x : V k, card (fun a => A a && B (x + a)) = 1 := by
    intro x
    obtain ⟨a, b, ha, hb, e⟩ := hc.span x
    refine (card_congr (T := fun a' => decide (a' = a)) (fun a' => ?_)).trans (card_single a)
    have xa : x + a = b := by rw [e, AbelianWalsh.add_comm a b, add_right_cancel']
    by_cases h : a' = a
    · rw [h, ha, xa, hb, decide_eq_true rfl]; rfl
    · rw [decide_eq_false h]
      cases hA : A a'
      · rfl
      · cases hB : B (x + a')
        · rfl
        · have m : b + (x + a') = a' + a := by
            rw [e, AbelianWalsh.add_comm a b, AbelianWalsh.add_assoc b a a', add_cancel,
              AbelianWalsh.add_comm]
          have mB := hc.right.add _ _ hb hB
          rw [m] at mB
          exact absurd (add_eq_zero.1 (hc.disj _ (hc.left.add _ _ hA ha) mB)) h
  rw [nsum_congr h1, nsum_congr h2, nsum_ite, nsum_const, Nat.mul_one] at h
  exact h

theorem Complementary.card_union {k : Nat} {A B : Subset k} (hc : Complementary A B) :
    card (union A B) + 1 = card A + card B := by
  have h := card_union_inter A B
  have i : card (fun x => A x && B x) = 1 := by
    refine (card_congr (T := fun x => decide (x = 0)) (fun x => ?_)).trans (card_single_zero k)
    by_cases e : x = 0
    · rw [e, hc.left.zero, hc.right.zero]; exact (decide_eq_true rfl).symm
    · rw [decide_eq_false e]
      cases hA : A x
      · rfl
      · cases hB : B x
        · rfl
        · exact absurd (hc.disj x hA hB) e
  rw [i] at h
  exact h

theorem Complementary.symm {k : Nat} {A B : Subset k} (hc : Complementary A B) : Complementary B A :=
  ⟨hc.right, hc.left, fun x => by
    obtain ⟨a, b, ha, hb, e⟩ := hc.span x
    exact ⟨b, a, hb, ha, by rw [e, AbelianWalsh.add_comm]⟩, fun x h1 h2 => hc.disj x h2 h1⟩

/-- Three points of a set with at least four points, avoiding one given point. -/
theorem three_avoid {k : Nat} (A : Subset k) (h : 4 ≤ card A) (a : V k) :
    ∃ x y z, A x = true ∧ A y = true ∧ A z = true ∧ x ≠ a ∧ y ≠ a ∧ z ≠ a ∧
      x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  have bound : ∀ S T : Subset k, card (fun x => S x || T x) ≤ card S + card T := fun S T => by
    have := card_union_inter S T; omega
  have h1 : card (fun x => decide (x = a)) < card A := by rw [card_single]; omega
  obtain ⟨x, hx, nx⟩ := exists_mem_not h1
  have h2 : card (fun u => decide (u = a) || decide (u = x)) < card A := by
    have := bound (fun u => decide (u = a)) (fun u => decide (u = x))
    rw [card_single, card_single] at this; omega
  obtain ⟨y, hy, ny⟩ := exists_mem_not h2
  have h3 : card (fun u => (decide (u = a) || decide (u = x)) || decide (u = y)) < card A := by
    have h4 := bound (fun u => decide (u = a) || decide (u = x)) (fun u => decide (u = y))
    have h5 := bound (fun u => decide (u = a)) (fun u => decide (u = x))
    rw [card_single] at h4
    rw [card_single, card_single] at h5; omega
  obtain ⟨z, hz, nz⟩ := exists_mem_not h3
  rw [Bool.or_eq_false_iff] at ny nz
  rw [Bool.or_eq_false_iff] at nz
  exact ⟨x, y, z, hx, hy, hz, of_decide_eq_false nx, of_decide_eq_false ny.1,
    of_decide_eq_false nz.1.1, fun e => of_decide_eq_false ny.2 e.symm,
    fun e => of_decide_eq_false nz.1.2 e.symm, fun e => of_decide_eq_false nz.2 e.symm⟩

/-! ## The shapes of the five rules -/

/-- `S` lies in an affine hyperplane. -/
def InHyp {k : Nat} (S : Subset k) : Prop :=
  ∃ (l : V k → Bool) (c : Bool), Lin l ∧ (∃ x, l x = true) ∧ ∀ x, S x = true → l x = c

/-- `S` has a nonzero period. -/
def Period {k : Nat} (S : Subset k) : Prop := ∃ t : V k, t ≠ 0 ∧ ∀ x, S (x + t) = S x

/-- `S` is a translate of the union of two complementary subspaces, each with at least four points. -/
def Wedge {k : Nat} (S : Subset k) : Prop :=
  ∃ A B : Subset k, Complementary A B ∧ 4 ≤ card A ∧ 4 ≤ card B ∧
    ∃ c : V k, ∀ x, S x = union A B (x + c)

/-- What the last rule of the family says about a member. -/
def Struct {k : Nat} (S : Subset k) : Prop :=
  InHyp S ∨ InHyp (comp S) ∨ Period S ∨ Wedge S ∨ Wedge (comp S)

/-- `S` spans `F_2^k` linearly. -/
def Spans {k : Nat} (S : Subset k) : Prop :=
  ∀ l : V k → Bool, Lin l → (∀ x, S x = true → l x = false) → ∀ x, l x = false

theorem comp_twice {k : Nat} (S : Subset k) : comp (comp S) = S :=
  funext fun x => Bool.not_not (S x)

theorem Period.compl {k : Nat} {S : Subset k} (h : Period S) : Period (comp S) := by
  obtain ⟨t, h0, h⟩ := h
  exact ⟨t, h0, fun x => congrArg (!·) (h x)⟩

theorem Struct.compl {k : Nat} {S : Subset k} (h : Struct S) : Struct (comp S) := by
  unfold Struct at *
  rw [comp_twice]
  rcases h with h | h | h | h | h
  · exact .inr (.inl h)
  · exact .inl h
  · exact .inr (.inr (.inl h.compl))
  · exact .inr (.inr (.inr (.inr h)))
  · exact .inr (.inr (.inr (.inl h)))

theorem InHyp.pre {k : Nat} {S : Subset k} (h : InHyp S) (f : LinIso k) (b : V k) :
    InHyp (fun x => S (f.to x + b)) := by
  obtain ⟨l, c, hl, ⟨w, hw⟩, h⟩ := h
  refine ⟨fun x => l (f.to x), c ^^ l b, fun x y => ?_, ⟨f.inv w, ?_⟩, fun x hx => ?_⟩
  · show l (f.to (x + y)) = _
    rw [f.map_add, hl]
  · show l (f.to (f.inv w)) = true
    rw [f.to_inv]; exact hw
  · have := h _ hx
    rw [hl] at this
    show l (f.to x) = (c ^^ l b)
    rw [← this]
    cases l (f.to x) <;> cases l b <;> rfl

theorem Period.pre {k : Nat} {S : Subset k} (h : Period S) (f : LinIso k) (b : V k) :
    Period (fun x => S (f.to x + b)) := by
  obtain ⟨t, ht, h⟩ := h
  refine ⟨f.inv t, fun e => ht ?_, fun x => ?_⟩
  · rw [← f.to_inv t, e, f.map_zero]
  · show S (f.to (x + f.inv t) + b) = S (f.to x + b)
    rw [f.map_add, f.to_inv, AbelianWalsh.add_assoc, AbelianWalsh.add_comm t b,
      ← AbelianWalsh.add_assoc, h]

theorem IsSub.pre {k : Nat} {A : Subset k} (h : IsSub A) (f : LinIso k) :
    IsSub (fun x => A (f.to x)) :=
  ⟨by show A (f.to 0) = true; rw [f.map_zero]; exact h.zero, fun x y hx hy => by
    show A (f.to (x + y)) = true
    rw [f.map_add]; exact h.add _ _ hx hy⟩

theorem Complementary.pre {k : Nat} {A B : Subset k} (h : Complementary A B) (f : LinIso k) :
    Complementary (fun x => A (f.to x)) (fun x => B (f.to x)) := by
  refine ⟨h.left.pre f, h.right.pre f, fun x => ?_, fun x h1 h2 => ?_⟩
  · obtain ⟨a, b, ha, hb, e⟩ := h.span (f.to x)
    refine ⟨f.inv a, f.inv b, ?_, ?_, ?_⟩
    · show A (f.to (f.inv a)) = true
      rw [f.to_inv]; exact ha
    · show B (f.to (f.inv b)) = true
      rw [f.to_inv]; exact hb
    · rw [← f.inv_add, ← e, f.inv_to]
  · have := h.disj _ h1 h2
    rw [← f.inv_to x, this]; exact f.symm.map_zero

theorem Wedge.pre {k : Nat} {S : Subset k} (h : Wedge S) (f : LinIso k) (b : V k) :
    Wedge (fun x => S (f.to x + b)) := by
  obtain ⟨A, B, hc, ha, hb, c, h⟩ := h
  refine ⟨_, _, hc.pre f, by rw [card_perm]; exact ha, by rw [card_perm]; exact hb,
    f.inv (b + c), fun x => ?_⟩
  show S (f.to x + b) = union A B (f.to (x + f.inv (b + c)))
  rw [f.map_add, f.to_inv, ← AbelianWalsh.add_assoc]; exact h _

theorem Struct.pre {k : Nat} {S : Subset k} (h : Struct S) (f : LinIso k) (b : V k) :
    Struct (fun x => S (f.to x + b)) := by
  rcases h with h | h | h | h | h
  · exact .inl (h.pre f b)
  · exact .inr (.inl (h.pre f b))
  · exact .inr (.inr (.inl (h.pre f b)))
  · exact .inr (.inr (.inr (.inl (h.pre f b))))
  · exact .inr (.inr (.inr (.inr (h.pre f b))))

/-- A subspace with fewer than four points lies in `{0, a}`. -/
theorem IsSub.small {k : Nat} {A : Subset k} (h : IsSub A) (hs : ¬ 4 ≤ card A) :
    ∃ a, A a = true ∧ ∀ x, A x = true → x = 0 ∨ x = a := by
  by_cases h0 : ∃ a, A a = true ∧ a ≠ 0
  · obtain ⟨a, ha, a0⟩ := h0
    refine ⟨a, ha, fun x hx => ?_⟩
    by_cases x0 : x = 0
    · exact .inl x0
    by_cases xa : x = a
    · exact .inr xa
    refine absurd ?_ hs
    let T : Subset k := fun u => ((decide (u = 0) || decide (u = a)) || decide (u = x)) ||
      decide (u = x + a)
    have d : ∀ (S : Subset k) (p : V k), S p = false →
        card (fun u => S u || decide (u = p)) = card S + 1 := by
      intro S p hp
      rw [card_union_disj, card_single]
      intro u h1 h2
      rw [of_decide_eq_true h2, hp] at h1
      exact Bool.noConfusion h1
    have n1 : x + a ≠ 0 := add_ne_zero xa
    have n2 : x + a ≠ a := fun e => x0 (by
      have := add_right_cancel' x a
      rw [e, AbelianWalsh.add_self] at this; exact this.symm)
    have n3 : x + a ≠ x := fun e => a0 (add_left_eq_self.1 e)
    have c4 : card T = 4 := by
      show card (fun u => ((decide (u = 0) || decide (u = a)) || decide (u = x)) ||
        decide (u = x + a)) = 4
      rw [d _ _ (by simp only [decide_eq_false n1, decide_eq_false n2, decide_eq_false n3,
          Bool.or_false]),
        d _ _ (by simp only [decide_eq_false x0, decide_eq_false xa, Bool.or_false]),
        d _ _ (decide_eq_false a0), card_single]
    rw [← c4]
    refine card_mono (fun u hu => ?_)
    simp only [T, Bool.or_eq_true, decide_eq_true_eq] at hu
    rcases hu with ((e | e) | e) | e
    · rw [e]; exact h.zero
    · rw [e]; exact ha
    · rw [e]; exact hx
    · rw [e]; exact h.add _ _ hx ha
  · refine ⟨0, h.zero, fun x hx => .inl ?_⟩
    by_cases x0 : x = 0
    · exact x0
    · exact absurd ⟨x, hx, x0⟩ h0

/-- A wedge with a small side has a complement inside a hyperplane. -/
theorem small_wedge {k : Nat} (hk : k ≠ 0) {A B : Subset k} (hc : Complementary A B)
    (hs : ¬ 4 ≤ card A) : InHyp (comp (union A B)) := by
  obtain ⟨a, haA, ha⟩ := hc.left.small hs
  cases haB : B a with
  | false =>
    have split : ∀ x, B x = false → ∃ b, B b = true ∧ x = a + b := by
      intro x hx
      obtain ⟨u, b, hu, hb, e⟩ := hc.span x
      rcases ha u hu with h | h
      · rw [h, AbelianWalsh.zero_add] at e
        rw [e, hb] at hx; exact Bool.noConfusion hx
      · exact ⟨b, hb, by rw [e, h]⟩
    have out : ∀ b, B b = true → B (a + b) = false := by
      intro b hb
      cases h : B (a + b)
      · rfl
      · have := hc.right.add _ _ h hb
        rw [add_right_cancel', haB] at this; exact Bool.noConfusion this
    refine ⟨fun x => !B x, true, fun x y => ?_, ⟨a, by simp only [haB, Bool.not_false]⟩,
      fun x hx => ?_⟩
    · show (!B (x + y)) = (!B x ^^ !B y)
      cases hx : B x <;> cases hy : B y
      · obtain ⟨b, hb, e⟩ := split x hx
        obtain ⟨b', hb', e'⟩ := split y hy
        have : x + y = b + b' := by
          rw [e, e', AbelianWalsh.add_assoc, add_left_comm b a b', add_cancel]
        rw [this, hc.right.add _ _ hb hb']; rfl
      · obtain ⟨b, hb, e⟩ := split x hx
        have : x + y = a + (b + y) := by rw [e, AbelianWalsh.add_assoc]
        rw [this, out _ (hc.right.add _ _ hb hy)]; rfl
      · obtain ⟨b, hb, e⟩ := split y hy
        have : x + y = a + (x + b) := by rw [e, add_left_comm]
        rw [this, out _ (hc.right.add _ _ hx hb)]; rfl
      · rw [hc.right.add _ _ hx hy]; rfl
    · change (!(A x || B x)) = true at hx
      cases hB : B x
      · show (!B x) = true
        rw [hB]; rfl
      · rw [hB, Bool.or_true] at hx; exact Bool.noConfusion hx
  | true =>
    have a0 : a = 0 := hc.disj a haA haB
    have full : ∀ x, B x = true := by
      intro x
      obtain ⟨u, b, hu, hb, e⟩ := hc.span x
      have u0 : u = 0 := by
        rcases ha u hu with h | h
        · exact h
        · rw [h, a0]
      rw [e, u0, AbelianWalsh.zero_add]; exact hb
    obtain ⟨t, ht⟩ : ∃ t : V k, t ≠ 0 := by
      cases k with
      | zero => exact absurd rfl hk
      | succ k =>
        exact ⟨cons true 0, fun e => Bool.noConfusion (congrArg head e : true = false)⟩
    obtain ⟨w, hw⟩ := exists_dot_true ht
    refine ⟨dot t, false, lin_dot t, ⟨w, hw⟩, fun x hx => ?_⟩
    change (!(A x || B x)) = true at hx
    rw [full x, Bool.or_true] at hx; exact Bool.noConfusion hx

/-- Every member of the family in positive dimension has one of the five shapes. -/
theorem U.struct {k : Nat} {S : Subset k} (h : U k S) : k ≠ 0 → Struct S := by
  induction h with
  | empty => intro h; exact absurd rfl h
  | affine f b _ ih => intro h; exact (ih h).pre f b
  | compl _ ih => intro h; exact (ih h).compl
  | ghost _ _ =>
    intro _
    refine .inl ⟨head, false, fun _ _ => rfl, ⟨cons true 0, rfl⟩, fun x hx => ?_⟩
    change (!head x && _) = true at hx
    rw [Bool.and_eq_true] at hx
    cases h : head x
    · rfl
    · rw [h] at hx; exact Bool.noConfusion hx.1
  | @cone k S _ _ =>
    intro _
    refine .inr (.inr (.inl ⟨cons true 0,
      fun e => Bool.noConfusion (congrArg head e : true = false), fun x => ?_⟩))
    show S (tail x + 0) = S (tail x)
    rw [AbelianWalsh.add_zero]
  | @wedge k A B hc =>
    intro hk
    by_cases ha : 4 ≤ card A
    · by_cases hb : 4 ≤ card B
      · exact .inr (.inr (.inr (.inl ⟨A, B, hc, ha, hb, 0, fun x => by
          rw [AbelianWalsh.add_zero]⟩)))
      · have e : union A B = union B A := funext fun x => Bool.or_comm _ _
        rw [e]
        exact .inr (.inl (small_wedge hk hc.symm hb))
    · exact .inr (.inl (small_wedge hk hc ha))

/-! ## The two colour classes -/

theorem wedge_card {k : Nat} {S : Subset k} (h : Wedge S) :
    ∃ a b, 4 ≤ a ∧ 4 ≤ b ∧ a % 2 = 0 ∧ b % 2 = 0 ∧ card S + 1 = a + b ∧ 2 ^ k = a * b := by
  obtain ⟨A, B, hc, ha, hb, c, hS⟩ := h
  have ev : ∀ A : Subset k, IsSub A → 4 ≤ card A → card A % 2 = 0 := by
    intro A hA h4
    have h1 : card (fun x => decide (x = (0 : V k))) < card A := by rw [card_single_zero]; omega
    obtain ⟨t, ht, t0⟩ := exists_mem_not h1
    refine even_of_period A t (of_decide_eq_false t0) (fun x => ?_)
    cases hx : A x
    · cases h : A (x + t)
      · rfl
      · have := hA.add _ _ h ht
        rw [add_right_cancel', hx] at this; exact Bool.noConfusion this
    · exact hA.add _ _ hx ht
  refine ⟨card A, card B, ha, hb, ev A hc.left ha, ev B hc.right hb, ?_, hc.card_mul.symm⟩
  rw [card_congr hS, card_translate (union A B) c]
  exact hc.card_union

/-- A wedge is broken by every nonzero shift at three or more points. -/
theorem wedge_shift {k : Nat} {A B : Subset k} (hc : Complementary A B) (ha : 4 ≤ card A)
    (hb : 4 ≤ card B) (t : V k) (ht : t ≠ 0) :
    ∃ x y z, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ ∀ u, (u = x ∨ u = y ∨ u = z) →
      union A B u = true ∧ union A B (u + t) = false := by
  have key : ∀ A B : Subset k, Complementary A B → 4 ≤ card A → A t = false →
      ∃ x y z, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ ∀ u, (u = x ∨ u = y ∨ u = z) →
        A u = true ∧ A (u + t) = false ∧ B (u + t) = false := by
    intro A B hc ha htA
    obtain ⟨a, b, haA, hbB, hab⟩ := hc.span t
    obtain ⟨x, y, z, hx, hy, hz, x1, y1, z1, h1, h2, h3⟩ := three_avoid A ha a
    refine ⟨x, y, z, h1, h2, h3, ?_⟩
    have gen : ∀ u, A u = true → u ≠ a → A u = true ∧ A (u + t) = false ∧ B (u + t) = false := by
      intro u hu hua
      refine ⟨hu, ?_, ?_⟩
      · cases h : A (u + t)
        · rfl
        · have := hc.left.add _ _ hu h
          rw [add_cancel, htA] at this; exact Bool.noConfusion this
      · cases h : B (u + t)
        · rfl
        · have h' := hc.right.add _ _ h hbB
          rw [hab, AbelianWalsh.add_assoc u, add_right_cancel'] at h'
          exact absurd (add_eq_zero.1 (hc.disj _ (hc.left.add _ _ hu haA) h')) hua
    intro u hu
    rcases hu with e | e | e <;> rw [e]
    · exact gen _ hx x1
    · exact gen _ hy y1
    · exact gen _ hz z1
  cases htA : A t
  · obtain ⟨x, y, z, h1, h2, h3, h⟩ := key A B hc ha htA
    refine ⟨x, y, z, h1, h2, h3, fun u hu => ?_⟩
    obtain ⟨p, q, r⟩ := h u hu
    unfold union
    rw [p, q, r]; exact ⟨rfl, rfl⟩
  · have htB : B t = false := by
      cases h : B t
      · rfl
      · exact absurd (hc.disj _ htA h) ht
    obtain ⟨x, y, z, h1, h2, h3, h⟩ := key B A hc.symm hb htB
    refine ⟨x, y, z, h1, h2, h3, fun u hu => ?_⟩
    obtain ⟨p, q, r⟩ := h u hu
    unfold union
    rw [p, q, r, Bool.or_true]; exact ⟨rfl, rfl⟩

/-- A set whose shift-by-`t` defect lies in `{0, t}` is not a wedge. -/
theorem wedge_no_small_defect {k : Nat} {S : Subset k} (h : Wedge S) (t : V k) (ht : t ≠ 0)
    (d : ∀ x, x ≠ 0 → x ≠ t → S (x + t) = S x) : False := by
  obtain ⟨A, B, hc, ha, hb, c, hS⟩ := h
  obtain ⟨x, y, z, h1, h2, h3, h⟩ := wedge_shift hc ha hb t ht
  have bad : ∀ u, (u = x ∨ u = y ∨ u = z) → u = c ∨ u = t + c := by
    intro u hu
    by_cases n1 : u = c
    · exact .inl n1
    by_cases n2 : u = t + c
    · exact .inr n2
    have e1 : u + c ≠ 0 := add_ne_zero n1
    have e2 : u + c ≠ t := fun e => n2 (by rw [← e, add_right_cancel'])
    have := d _ e1 e2
    have s1 : u + c + t + c = u + t := by
      rw [AbelianWalsh.add_assoc u c t, AbelianWalsh.add_comm c t, ← AbelianWalsh.add_assoc,
        add_right_cancel']
    rw [hS, hS, s1, add_right_cancel', (h u hu).1, (h u hu).2] at this
    exact Bool.noConfusion this
  rcases bad x (.inl rfl) with a | a <;> rcases bad y (.inr (.inl rfl)) with b | b <;>
    rcases bad z (.inr (.inr rfl)) with e | e
  all_goals first
    | exact h1 (a.trans b.symm)
    | exact h2 (a.trans e.symm)
    | exact h3 (b.trans e.symm)

section
variable {k : Nat} {Q R : Subset k}

theorem card_colours (q0 : Q 0 = false) (r0 : R 0 = false) (dj : ∀ x, Q x = true → R x = false)
    (cov : ∀ x, x ≠ 0 → Q x = true ∨ R x = true) : card Q + card R + 1 = 2 ^ k := by
  have h1 : card (union Q R) = card Q + card R :=
    card_union_disj (fun x a b => by rw [dj x a] at b; exact Bool.noConfusion b)
  have h2 : card (fun x => union Q R x || decide (x = 0)) = card (union Q R) + 1 := by
    rw [card_union_disj, card_single_zero]
    intro x a b
    rw [of_decide_eq_true b] at a
    unfold union at a
    rw [q0, r0] at a; exact Bool.noConfusion a
  have h3 : ∀ x : V k, (union Q R x || decide (x = 0)) = true := by
    intro x
    by_cases h : x = 0
    · rw [decide_eq_true h, Bool.or_true]
    · rcases cov x h with a | a <;> unfold union <;> rw [a]
      · rfl
      · rw [Bool.or_true]; rfl
  rw [card_congr h3, card_univ] at h2
  omega

/-- A two-point set does not span in dimension at least three. -/
theorem not_spans_two (hk : 3 ≤ k) (S : Subset k) (p q : V k) (h : ∀ x, S x = true → x = p ∨ x = q) :
    ¬ Spans S := by
  intro hS
  match k, hk, S, p, q, h, hS with
  | n + 3, _, S, p, q, h, hS =>
    have key : ∀ a1 a2 a3 b1 b2 b3 : Bool, ∃ c1 c2 c3 : Bool, (c1 || c2 || c3) = true ∧
        ((c1 && a1) ^^ ((c2 && a2) ^^ (c3 && a3))) = false ∧
        ((c1 && b1) ^^ ((c2 && b2) ^^ (c3 && b3))) = false := by decide
    obtain ⟨c1, c2, c3, nz, hp, hq⟩ := key (head p) (head (tail p)) (head (tail (tail p)))
      (head q) (head (tail q)) (head (tail (tail q)))
    let s : V (n + 3) := cons c1 (cons c2 (cons c3 0))
    have ds : ∀ x : V (n + 3), dot s x =
        ((c1 && head x) ^^ ((c2 && head (tail x)) ^^ (c3 && head (tail (tail x))))) := by
      intro x
      show ((c1 && head x) ^^ ((c2 && head (tail x)) ^^
        ((c3 && head (tail (tail x))) ^^ dot 0 (tail (tail (tail x)))))) = _
      rw [dot_zero_left, Bool.xor_false]
    have van := hS (dot s) (lin_dot s) (fun x hx => by
      rcases h x hx with e | e <;> rw [e, ds]
      · exact hp
      · exact hq)
    have v1 := van (cons true (cons false (cons false 0)))
    have v2 := van (cons false (cons true (cons false 0)))
    have v3 := van (cons false (cons false (cons true 0)))
    rw [ds] at v1 v2 v3
    simp only [head_cons, tail_cons, Bool.and_true, Bool.and_false, Bool.xor_false,
      Bool.false_xor] at v1 v2 v3
    rw [v1, v2, v3] at nz
    exact Bool.noConfusion nz

theorem three_points (hk : 3 ≤ k) (hQ : Spans Q) :
    ∃ p q r, Q p = true ∧ Q q = true ∧ Q r = true ∧ p ≠ q ∧ p ≠ r ∧ q ≠ r := by
  have more : ∀ a b : V k, ∃ x, Q x = true ∧ x ≠ a ∧ x ≠ b := by
    intro a b
    by_cases h : ∃ x, Q x = true ∧ x ≠ a ∧ x ≠ b
    · exact h
    · refine absurd hQ (not_spans_two hk Q a b (fun x hx => ?_))
      by_cases ea : x = a
      · exact .inl ea
      by_cases eb : x = b
      · exact .inr eb
      exact absurd ⟨x, hx, ea, eb⟩ h
  obtain ⟨p, hp, _, _⟩ := more 0 0
  obtain ⟨q, hq, qp, _⟩ := more p p
  obtain ⟨r, hr, rp, rq⟩ := more p q
  exact ⟨p, q, r, hp, hq, hr, Ne.symm qp, Ne.symm rp, Ne.symm rq⟩

theorem compl_not_hyp (dj : ∀ x, Q x = true → R x = false) (r0 : R 0 = false) (hQ : Spans Q)
    : ¬ InHyp (comp R) := by
  rintro ⟨l, c, hl, ⟨w, hw⟩, h⟩
  have c0 : c = false := by
    rw [← h 0 (by show (!R 0) = true; rw [r0]; rfl), hl.zero]
  have := hQ l hl (fun x hx => by
    rw [h x (by show (!R x) = true; rw [dj x hx]; rfl), c0]) w
  rw [hw] at this; exact Bool.noConfusion this

/-- First case: `Q` does not lie in an affine hyperplane. -/
theorem not_hyp (hk : 3 ≤ k) (r0 : R 0 = false)
    (dj : ∀ x, Q x = true → R x = false) (cov : ∀ x, x ≠ 0 → Q x = true ∨ R x = true)
    (hQ : Spans Q) (hR : Spans R) (sR : Struct R) : ¬ InHyp Q := by
  rintro ⟨l, c, hl, ⟨w, hw⟩, h⟩
  have hc : c = true := by
    cases c
    · have := hQ l hl h w
      rw [hw] at this; exact Bool.noConfusion this
    · rfl
  subst hc
  obtain ⟨p, q, r, hp, hq, hr, pq, pr, qr⟩ := three_points hk hQ
  have hH : ∀ x, x ≠ 0 → l x = false → R x = true := by
    intro x x0 h1
    rcases cov x x0 with hx | hx
    · rw [h x hx] at h1; exact Bool.noConfusion h1
    · exact hx
  have f2 : ∀ x, Q x = true → ∀ y, Q y = true → l (x + y) = false := fun x hx y hy => by
    rw [hl, h x hx, h y hy]; rfl
  have notQ : ∀ x, R x = true → Q x = false := by
    intro x hx
    cases hQx : Q x
    · rfl
    · rw [dj x hQx] at hx; exact Bool.noConfusion hx
  rcases sR with ⟨m, d, hm, ⟨mw, hmw⟩, hk'⟩ | k' | ⟨t, ht, k'⟩ | k' | ⟨A, B, hc, ha, hb, c, k'⟩
  · have a1 := hk' _ (hH _ (add_ne_zero pq) (f2 p hp q hq))
    have a2 := hk' _ (hH _ (add_ne_zero pr) (f2 p hp r hr))
    have a3 := hk' _ (hH _ (add_ne_zero qr) (f2 q hq r hr))
    have e : (p + q) + (p + r) = q + r := by
      rw [AbelianWalsh.add_comm p q, AbelianWalsh.add_assoc, add_cancel]
    have d0 : d = false := by
      rw [← e, hm, a1, a2, Bool.xor_self] at a3
      exact a3.symm
    have := hR m hm (fun x hx => by rw [hk' x hx, d0]) mw
    rw [hmw] at this; exact Bool.noConfusion this
  · exact compl_not_hyp dj r0 hQ k'
  · have tR : R t = false := by
      cases hRt : R t
      · rfl
      · have := k' t
        rw [AbelianWalsh.add_self, r0, hRt] at this; exact Bool.noConfusion this
    have tQ : Q t = true := by
      rcases cov t ht with a | a
      · exact a
      · rw [tR] at a; exact Bool.noConfusion a
    obtain ⟨u, hu, hut⟩ : ∃ u, Q u = true ∧ u ≠ t := by
      by_cases e : p = t
      · exact ⟨q, hq, fun e' => pq (e.trans e'.symm)⟩
      · exact ⟨p, hp, e⟩
    have := hH _ (add_ne_zero hut) (f2 u hu t tQ)
    rw [k', dj u hu] at this; exact Bool.noConfusion this
  · obtain ⟨s, hs, hs1⟩ : ∃ s, R s = true ∧ l s = true := by
      by_cases e : ∃ s, R s = true ∧ l s = true
      · exact e
      · have := hR l hl (fun x hx => by
          cases hlx : l x
          · rfl
          · exact absurd ⟨x, hx, hlx⟩ e) w
        rw [hw] at this; exact Bool.noConfusion this
    have hle : card (comp R) ≤ card R := by
      rw [← card_translate R s]
      refine card_mono (fun x hx => ?_)
      change (!R x) = true at hx
      have hRx : R x = false := by
        cases h : R x
        · rfl
        · rw [h] at hx; exact Bool.noConfusion hx
      by_cases h0 : x = 0
      · rw [h0, AbelianWalsh.zero_add]; exact hs
      · have hxQ : Q x = true := by
          rcases cov x h0 with a | a
          · exact a
          · rw [hRx] at a; exact Bool.noConfusion a
        refine hH _ (add_ne_zero (fun e => ?_)) ?_
        · rw [e, hs] at hRx; exact Bool.noConfusion hRx
        · rw [hl, h x hxQ, hs1]; rfl
    have hsum : card R + card (comp R) = 2 ^ k := card_compl R
    obtain ⟨a, b, ha, hb, _, _, h1, h2⟩ := wedge_card k'
    have m1 : 4 * b ≤ a * b := Nat.mul_le_mul_right b ha
    have m2 : a * 4 ≤ a * b := Nat.mul_le_mul_left a hb
    omega
  · have key : ∀ A B : Subset k, IsSub A → 4 ≤ card A → A c = true →
        (∀ x, comp R x = union A B (x + c)) → False := by
      intro A B hA ha hcA k'
      obtain ⟨x, y, _, hx, hy, _, x0, y0, _, xy, _, _⟩ := three_avoid A ha 0
      have inQ : ∀ u, A u = true → u ≠ 0 → Q u = true := by
        intro u hu u0
        rcases cov u u0 with a | a
        · exact a
        · have := k' u
          unfold comp union at this
          rw [a, hA.add _ _ hu hcA] at this; exact Bool.noConfusion this
      have := f2 x (inQ x hx x0) y (inQ y hy y0)
      rw [h _ (inQ _ (hA.add _ _ hx hy) (add_ne_zero xy))] at this
      exact Bool.noConfusion this
    have z := k' 0
    unfold comp at z
    rw [r0, AbelianWalsh.zero_add] at z
    unfold union at z
    cases hAc : A c
    · rw [hAc, Bool.false_or] at z
      exact key B A hc.right hb z.symm (fun x => (k' x).trans (Bool.or_comm _ _))
    · exact key A B hc.left ha hAc k'

theorem period_vs_wedge (dj : ∀ x, Q x = true → R x = false)
    (cov : ∀ x, x ≠ 0 → Q x = true ∨ R x = true) (hp : Period Q) :
    ¬ (Wedge R ∨ Wedge (comp R)) := by
  obtain ⟨t, ht, k'⟩ := hp
  have d : ∀ x, x ≠ 0 → x ≠ t → R (x + t) = R x := by
    intro x h0 h1
    have a : ∀ y, y ≠ 0 → R y = !Q y := by
      intro y hy
      cases hQ : Q y
      · rcases cov y hy with b | b
        · rw [hQ] at b; exact Bool.noConfusion b
        · exact b
      · exact dj y hQ
    rw [a _ h0, a _ (add_ne_zero h1), k']
  rintro (h | h)
  · exact wedge_no_small_defect h t ht d
  · exact wedge_no_small_defect h t ht fun x h0 h1 => congrArg (!·) (d x h0 h1)

theorem odd_of_wedge (hk : k ≠ 0) {S : Subset k} (h : Wedge S ∨ Wedge (comp S)) : card S % 2 = 1 := by
  have hs : card S + card (comp S) = 2 ^ k := card_compl S
  have p2 : 2 ^ k % 2 = 0 := by
    cases k with
    | zero => exact absurd rfl hk
    | succ k => rw [Nat.pow_succ]; omega
  rcases h with h | h <;> obtain ⟨a, b, _, _, ea, eb, h1, _⟩ := wedge_card h <;> omega

/-- Two complementary colours of the nonzero vectors, both of one of the five shapes, cannot both
span, in dimension at least three. -/
theorem missing_point (hk : 3 ≤ k) (q0 : Q 0 = false) (r0 : R 0 = false)
    (dj : ∀ x, Q x = true → R x = false) (cov : ∀ x, x ≠ 0 → Q x = true ∨ R x = true)
    (sQ : Struct Q) (sR : Struct R) : ¬ (Spans Q ∧ Spans R) := by
  rintro ⟨hQ, hR⟩
  have dj' : ∀ x, R x = true → Q x = false := by
    intro x h
    cases hQx : Q x
    · rfl
    · rw [dj x hQx] at h; exact Bool.noConfusion h
  have cov' : ∀ x, x ≠ 0 → R x = true ∨ Q x = true := fun x h => (cov x h).symm
  have nQ := not_hyp hk r0 dj cov hQ hR sR
  have nR := not_hyp hk q0 dj' cov' hR hQ sQ
  have cQ : ¬ InHyp (comp Q) := compl_not_hyp dj' q0 hR
  have cR : ¬ InHyp (comp R) := compl_not_hyp dj r0 hQ
  have tQ : Period Q ∨ (Wedge Q ∨ Wedge (comp Q)) := by
    rcases sQ with h | h | h | h | h
    · exact absurd h nQ
    · exact absurd h cQ
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  have tR : Period R ∨ (Wedge R ∨ Wedge (comp R)) := by
    rcases sR with h | h | h | h | h
    · exact absurd h nR
    · exact absurd h cR
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  rcases tQ with p | w
  · rcases tR with p' | w'
    · obtain ⟨t, ht, k1⟩ := p
      obtain ⟨s, hs, l1⟩ := p'
      have t1 : Q t = false := by
        cases h : Q t
        · rfl
        · have := k1 t
          rw [AbelianWalsh.add_self, q0, h] at this; exact Bool.noConfusion this
      have s1 : R s = false := by
        cases h : R s
        · rfl
        · have := l1 s
          rw [AbelianWalsh.add_self, r0, h] at this; exact Bool.noConfusion this
      have tR' : R t = true := by
        rcases cov t ht with a | a
        · rw [t1] at a; exact Bool.noConfusion a
        · exact a
      have sQ' : Q s = true := by
        rcases cov s hs with a | a
        · exact a
        · rw [s1] at a; exact Bool.noConfusion a
      have t2 : R (t + s) = true := by rw [l1]; exact tR'
      have s2 : Q (t + s) = true := by rw [AbelianWalsh.add_comm, k1]; exact sQ'
      rw [dj _ s2] at t2; exact Bool.noConfusion t2
    · exact period_vs_wedge dj cov p w'
  · rcases tR with p' | w'
    · exact period_vs_wedge dj' cov' p' w
    · have k0 : k ≠ 0 := by omega
      have h1 := odd_of_wedge k0 w
      have h2 := odd_of_wedge k0 w'
      have h3 := card_colours q0 r0 dj cov
      have p2 : 2 ^ k % 2 = 0 := by
        cases k with
        | zero => exact absurd rfl k0
        | succ k => rw [Nat.pow_succ]; omega
      omega

end

/-- `S` is killed by some nonzero inner product. -/
def Deficient {k : Nat} (S : Subset k) : Prop := ∃ s : V k, s ≠ 0 ∧ ∀ x, S x = true → dot s x = false

theorem spans_of_not_deficient {k : Nat} {S : Subset k} (h : ¬ Deficient S) : Spans S := by
  intro l hl hv x
  obtain ⟨s, hs⟩ := hl.exists_dot
  by_cases s0 : s = 0
  · rw [hs, s0, dot_zero_left]
  · exact absurd ⟨s, s0, fun y hy => by rw [← hs]; exact hv y hy⟩ h

instance {k : Nat} (S : Subset k) : Decidable (Deficient S) := by unfold Deficient; infer_instance

/-- **Missing-Point Lemma** for the family `U`. For `k ≥ 1`, if `Q` and `R` partition the nonzero
vectors of `F_2^k` and both lie in `U k`, then some nonzero functional vanishes on `Q` or on `R`. -/
theorem missing_point_U {k : Nat} (hk : 1 ≤ k) (Q R : Subset k) (q0 : Q 0 = false) (r0 : R 0 = false)
    (dj : ∀ x, Q x = true → R x = false) (cov : ∀ x, x ≠ 0 → Q x = true ∨ R x = true)
    (hQ : U k Q) (hR : U k R) :
    ∃ s : V k, s ≠ 0 ∧ ((∀ x, Q x = true → dot s x = false) ∨ ∀ x, R x = true → dot s x = false) := by
  have finish : Deficient Q ∨ Deficient R →
      ∃ s : V k, s ≠ 0 ∧ ((∀ x, Q x = true → dot s x = false) ∨
        ∀ x, R x = true → dot s x = false) := by
    rintro (⟨s, s0, h⟩ | ⟨s, s0, h⟩)
    · exact ⟨s, s0, .inl h⟩
    · exact ⟨s, s0, .inr h⟩
  refine finish ?_
  by_cases dQ : Deficient Q
  · exact .inl dQ
  by_cases dR : Deficient R
  · exact .inr dR
  have k0 : k ≠ 0 := by omega
  by_cases h3 : 3 ≤ k
  · exact absurd ⟨spans_of_not_deficient dQ, spans_of_not_deficient dR⟩
      (missing_point h3 q0 r0 dj cov (hQ.struct k0) (hR.struct k0))
  have small : k = 1 ∨ k = 2 := by omega
  rcases small with e | e
  · subst e
    have key : ∀ Q R : V 1 → Bool, Q 0 = false → R 0 = false → (∀ x, Q x = true → R x = false) →
        Deficient (k := 1) Q ∨ Deficient (k := 1) R := by
      intro Q R q0 r0 dj
      have one : ∀ x : V 1, x = 0 ∨ x = cons true 0 := by decide
      have s0 : (cons true 0 : V 1) ≠ 0 := by decide
      have empty : ∀ S : Subset 1, S 0 = false → S (cons true 0) = false → Deficient S := by
        intro S a b
        refine ⟨cons true 0, s0, fun x hx => ?_⟩
        rcases one x with h | h <;> rw [h] at hx
        · rw [a] at hx; exact Bool.noConfusion hx
        · rw [b] at hx; exact Bool.noConfusion hx
      cases h : Q (cons true 0)
      · exact .inl (empty Q q0 h)
      · exact .inr (empty R r0 (dj _ h))
    exact key Q R q0 r0 dj
  · subst e
    let T : Bool → Bool → Bool → Subset 2 := fun a b c x =>
      if head x then (if head (tail x) then c else a) else (head (tail x) && b)
    have key : ∀ a b c a' b' c' : Bool, (a = true → a' = false) → (b = true → b' = false) →
        (c = true → c' = false) → Deficient (T a b c) ∨ Deficient (T a' b' c') := by decide
    have shape : ∀ S : Subset 2, S 0 = false → S = T (S (cons true (cons false (0 : V 0))))
        (S (cons false (cons true (0 : V 0)))) (S (cons true (cons true (0 : V 0)))) := by
      intro S a
      have pts : ∀ x : V 2, x = 0 ∨ x = cons true (cons false (0 : V 0)) ∨
          x = cons false (cons true (0 : V 0)) ∨ x = cons true (cons true (0 : V 0)) := by decide
      funext x
      rcases pts x with h | h | h | h <;> rw [h]
      · exact a
      all_goals rfl
    have res := key (Q (cons true (cons false (0 : V 0)))) (Q (cons false (cons true (0 : V 0))))
      (Q (cons true (cons true (0 : V 0)))) (R (cons true (cons false (0 : V 0))))
      (R (cons false (cons true (0 : V 0)))) (R (cons true (cons true (0 : V 0))))
      (dj _) (dj _) (dj _)
    rw [← shape Q q0, ← shape R r0] at res
    exact res

end AbelianWalsh
