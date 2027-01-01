/- Local cocycles and augmented Forman curvature. Only the implicit Init prelude is used. -/

def forman (d triangles : Nat) : Int := 4 - 2 * (d : Int) + 3 * (triangles : Int)

namespace FCH

class Ab (G : Type) extends Add G, Neg G, Zero G where
  assoc : ∀ x y z : G, (x + y) + z = x + (y + z)
  comm : ∀ x y : G, x + y = y + x
  unit : ∀ x : G, 0 + x = x
  inv : ∀ x : G, -x + x = 0
  elems : List G
  nodup : elems.Nodup
  complete : ∀ x : G, x ∈ elems

variable {G : Type} [Ab G]

theorem add_assoc (x y z : G) : (x + y) + z = x + (y + z) := Ab.assoc x y z
theorem add_comm (x y : G) : x + y = y + x := Ab.comm x y
@[simp] theorem zero_add (x : G) : 0 + x = x := Ab.unit x
@[simp] theorem add_zero (x : G) : x + 0 = x := by rw [add_comm, zero_add]
@[simp] theorem neg_add (x : G) : -x + x = 0 := Ab.inv x
@[simp] theorem add_neg (x : G) : x + -x = 0 := by rw [add_comm, neg_add]

@[simp] theorem neg_add_cancel (x y : G) : -x + (x + y) = y := by
  rw [← add_assoc, neg_add, zero_add]

@[simp] theorem add_neg_cancel (x y : G) : x + (-x + y) = y := by
  rw [← add_assoc, add_neg, zero_add]

theorem cancel (x : G) {y z : G} (h : x + y = x + z) : y = z := by
  simpa only [neg_add_cancel] using congrArg (fun u => -x + u) h

@[simp] theorem neg_neg (x : G) : - -x = x := cancel (-x) (by simp)
@[simp] theorem neg_zero : -(0 : G) = 0 := by simpa only [add_zero] using neg_add (0 : G)

theorem exchange (a b c d : G) : a + b + (c + d) = a + c + (b + d) := by
  rw [add_assoc, add_assoc a c, ← add_assoc b, add_comm b c, add_assoc]

theorem neg_sum (x y : G) : -(x+y) = -x + -y := by
  apply cancel (x+y)
  rw [add_neg, exchange, add_neg, add_neg, add_zero]

def times (x : G) : Nat → G
  | 0 => 0
  | n+1 => times x n + x

@[simp] theorem times_zero (x : G) : times x 0 = 0 := rfl
theorem times_succ (x : G) (n : Nat) : times x (n+1) = times x n + x := rfl

structure Cayley (A : G → Prop) : Prop where
  zero : A 0
  symm : ∀ {x}, A x → A (-x)
  gen : ∀ B : G → Prop, B 0 → (∀ x y, B x → A y → B (x+y)) → ∀ x, B x

structure Subgroup (P : G → Prop) : Prop where
  zero : P 0
  add : ∀ {x y}, P x → P y → P (x + y)
  neg : ∀ {x}, P x → P (-x)

def coset (P : G → Prop) (x y : G) := P (-x + y)

noncomputable def members (P : G → Prop) : List G := by
  classical
  exact Ab.elems.filter (fun x => decide (P x))

noncomputable def size (P : G → Prop) := (members P).length

variable {P Q R : G → Prop}

@[simp] theorem mem_members (x : G) : x ∈ members P ↔ P x := by
  classical
  simp [members, Ab.complete x]

theorem nodup_members (P : G → Prop) : (members P).Nodup :=
  List.Nodup.sublist (List.filter_sublist) Ab.nodup

theorem size_pos : 0 < size P ↔ ∃ x, P x := by
  simp only [size, List.length_pos_iff_exists_mem, mem_members]

theorem size_le (h : ∀ x, P x → Q x) : size P ≤ size Q := by
  apply (nodup_members P).length_le_of_subset
  exact fun {x} hx => (mem_members x).mpr (h x ((mem_members x).mp hx))

theorem size_eq (h : ∀ x, P x ↔ Q x) : size P = size Q :=
  Nat.le_antisymm (size_le fun x => (h x).mp) (size_le fun x => (h x).mpr)

theorem size_cover (h : ∀ x, P x → Q x ∨ R x) : size P ≤ size Q + size R := by
  unfold size
  rw [← List.length_append]
  apply (nodup_members P).length_le_of_subset
  intro x hx
  simpa only [List.mem_append, mem_members] using h x ((mem_members x).mp hx)

theorem size_inj (f : G → G) (inj : ∀ {x y}, f x = f y → x = y)
    (h : ∀ x, P x → Q (f x)) : size P ≤ size Q := by
  have nd : ((members P).map f).Nodup := by
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp (fun {x y} ne eq => ne (inj eq)) (nodup_members P)
  unfold size
  rw [← List.length_map (f := f)]
  apply nd.length_le_of_subset
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  exact (mem_members _).mpr (h y ((mem_members _).mp hy))

theorem size_one (a : G) : size (fun x => x = a) = 1 := by
  have u : size (fun x => x = a) ≤ [a].length := by
    apply (nodup_members _).length_le_of_subset
    simp [List.subset_def]
  have l : 0 < size (fun x => x = a) := size_pos.mpr ⟨a, rfl⟩
  simp only [List.length_cons, List.length_nil] at u
  omega

theorem size_split (P Q : G → Prop) :
    size (fun x => P x ∧ Q x) + size (fun x => P x ∧ ¬ Q x) = size P := by
  classical
  unfold size members
  generalize Ab.elems (G := G) = l
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases ha : P a <;> by_cases hb : Q a <;>
      simp [ha, hb] at * <;> omega

theorem size_union (h : ∀ x, ¬ (P x ∧ Q x)) : size (fun x => P x ∨ Q x) = size P + size Q := by
  rw [← size_split (fun x => P x ∨ Q x) P]
  congr 1
  · exact size_eq fun _ => ⟨And.right, fun hp => ⟨.inl hp, hp⟩⟩
  · exact size_eq fun x => ⟨fun hx => hx.1.resolve_left hx.2, fun hq =>
      ⟨.inr hq, fun hp => h x ⟨hp, hq⟩⟩⟩

theorem full (h : ∀ x, P x → Q x) (le : size Q ≤ size P) : ∀ x, Q x → P x := by
  intro x hq
  apply Classical.byContradiction
  intro hp
  have l : 0 < size (fun a => Q a ∧ ¬ P a) := size_pos.mpr ⟨x, hq, hp⟩
  have e : size (fun a => Q a ∧ P a) = size P :=
    size_eq fun y => ⟨And.right, fun hy => ⟨h y hy, hy⟩⟩
  have := size_split Q P
  omega

theorem size_neg (P : G → Prop) : size (fun x => P (-x)) = size P := by
  have inj : ∀ {x y : G}, -x = -y → x = y :=
    fun h => by simpa using congrArg Neg.neg h
  exact Nat.le_antisymm (size_inj Neg.neg inj (fun _ h => h))
    (size_inj Neg.neg inj (fun x h => by simpa using h))

theorem size_translate (P : G → Prop) (a : G) : size (fun x => P (a+x)) = size P := by
  exact Nat.le_antisymm (size_inj (a + ·) (cancel a) (fun _ h => h))
    (size_inj (-a + ·) (cancel (-a)) (fun x h => by simpa using h))

noncomputable def p (A : G → Prop) := (size A + 1) / 3
noncomputable def r (A : G → Prop) (x : G) := size (fun y => A y ∧ A (x + y))
def Bound (A : G → Prop) := ∀ x, A x → size A - p A ≤ r A x

end FCH

namespace FCH
variable {G : Type} [Ab G] {A : G → Prop}

/-- Open neighbourhood of the identity. -/
def steps (A : G → Prop) (x : G) := A x ∧ x ≠ 0

theorem Cayley.steps_data (c : Cayley A) :
    ¬ steps A 0 ∧ (∀ x, steps A x → steps A (-x)) ∧
    (∀ x, A x ↔ steps A x ∨ x = 0) ∧
    (∀ B : G → Prop, B 0 → (∀ x y, B x → steps A y → B (x+y)) → ∀ x, B x) := by
  refine ⟨fun h => h.2 rfl, fun x h => ⟨c.symm h.1, ?_⟩, ?_, ?_⟩
  · intro e
    exact h.2 (by simpa using congrArg Neg.neg e)
  · intro x
    by_cases e : x = 0
    · subst x
      simp [c.zero]
    · simp [steps, e]
  · intro B b h
    apply c.gen B b
    intro x y hx hy
    by_cases e : y = 0
    · simpa [e] using hx
    · exact h x y hx ⟨hy, e⟩

noncomputable def curvature (A : G → Prop) (x : G) :=
  forman (size (steps A)) (r (steps A) x)

theorem size_drop (P : G → Prop) {a : G} (ha : P a) :
    size P = size (fun x => P x ∧ x ≠ a) + 1 := by
  have e : size (fun x => P x ∧ x = a) = 1 := by
    refine Eq.trans ?_ (size_one a)
    exact size_eq fun x => ⟨And.right, by rintro rfl; exact ⟨ha, rfl⟩⟩
  rw [← size_split P (fun x => x = a), e, Nat.add_comm]

theorem overlap_steps (c : Cayley A) {x : G} (hx : steps A x) :
    r A x = r (steps A) x + 2 := by
  let P := fun y => A y ∧ A (x+y)
  have h : P 0 := ⟨c.zero, by simpa using hx.1⟩
  have hn : P (-x) ∧ -x ≠ 0 :=
    ⟨⟨c.symm hx.1, by simpa using c.zero⟩, (c.steps_data.2.1 x hx).2⟩
  change size P = _
  rw [size_drop P h, size_drop (fun y => P y ∧ y ≠ 0) hn]
  have e : size (fun y => (P y ∧ y ≠ 0) ∧ y ≠ -x) = r (steps A) x := by
    apply size_eq
    intro y
    have eq : x+y = 0 ↔ y = -x :=
      ⟨fun he => cancel x (he.trans (add_neg x).symm), by rintro rfl; simp⟩
    simp only [P, steps, Ne, eq]
    exact ⟨fun h => ⟨⟨h.1.1.1,h.1.2⟩,h.1.1.2,h.2⟩,
      fun h => ⟨⟨⟨h.1.1,h.2.1⟩,h.1.2⟩,h.2.2⟩⟩
  rw [e]

theorem edge_curvature (c : Cayley A) {x : G} (hx : steps A x) :
    -1 ≤ curvature A x ↔ size A - p A ≤ r A x := by
  have d : size A = size (steps A) + 1 := size_drop A c.zero
  have t := overlap_steps c hx
  unfold curvature forman p
  omega

theorem curvature_iff (c : Cayley A) :
    (∀ x, steps A x → -1 ≤ curvature A x) ↔ Bound A := by
  constructor
  · intro h x hx
    by_cases e : x = 0
    · subst x
      have e' : r A 0 = size A := size_eq fun y => by simp
      rw [e']
      exact Nat.sub_le _ _
    · exact (edge_curvature c ⟨hx,e⟩).mp (h x ⟨hx,e⟩)
  · exact fun b x hx => (edge_curvature c hx).mpr (b x hx.1)
end FCH

namespace FCH

variable {G : Type} [Ab G] {A : G → Prop} {f : G → Int}

/-- The triangle equation for the trivial character. Values outside A play no role. -/
def LocalAdd (A : G → Prop) (f : G → Int) : Prop :=
  ∀ {x y}, A x → A y → A (x + y) → f (x + y) = f x + f y

theorem LocalAdd.zero (h : LocalAdd A f) (c : Cayley A) : f 0 = 0 := by
  have e := h c.zero c.zero (by simpa using c.zero)
  rw [zero_add] at e
  omega

theorem LocalAdd.odd (h : LocalAdd A f) (c : Cayley A) {x : G} (hx : A x) :
    f (-x) = -f x := by
  have e := h hx (c.symm hx) (by simpa using c.zero)
  rw [add_neg, h.zero c] at e
  omega

namespace Trivial

def vanishing (A : G → Prop) (f : G → Int) (x : G) : Prop := A x ∧ f x = 0
def pos (A : G → Prop) (f : G → Int) (x : G) : Prop := A x ∧ 0 < f x
def neg (A : G → Prop) (f : G → Int) (x : G) : Prop := A x ∧ f x < 0
def peak (A : G → Prop) (f : G → Int) (m : Int) (x : G) : Prop := A x ∧ f x = m
def lower (A : G → Prop) (f : G → Int) (m : Int) (x : G) : Prop :=
  pos A f x ∧ f x < m

structure Maximum (A : G → Prop) (f : G → Int) (m : Int) : Prop where
  positive : 0 < m
  reaches : ∃ x, peak A f m x
  upper : ∀ {x}, A x → f x ≤ m

theorem maximum_exists (c : Cayley A) (h : LocalAdd A f)
    (hn : ∃ y, A y ∧ f y ≠ 0) : ∃ m, Maximum A f m := by
  let l := (members A).map f
  have incl {x : G} (hx : A x) : f x ∈ l :=
    List.mem_map.mpr ⟨x, (mem_members x).mpr hx, rfl⟩
  obtain ⟨y, hy, hnz⟩ := hn
  cases he : l.max? with
  | none =>
    have hmem := incl hy
    rw [List.max?_eq_none_iff.mp he] at hmem
    exact False.elim (List.not_mem_nil hmem)
  | some m =>
    obtain ⟨hm, ub⟩ := List.max?_eq_some_iff.mp he
    obtain ⟨x, hx, hxm⟩ := List.mem_map.mp hm
    have hAx : A x := (mem_members x).mp hx
    refine ⟨m, ?_, ⟨x, hAx, hxm⟩, fun {_} hu => ub _ (incl hu)⟩
    have := ub _ (incl hy)
    have hn' := ub _ (incl (c.symm hy))
    rw [h.odd c hy] at hn'
    omega

variable {m : Int}

theorem vanishing_neg (c : Cayley A) (h : LocalAdd A f) {x : G}
    (hx : vanishing A f x) : vanishing A f (-x) :=
  ⟨c.symm hx.1, by rw [h.odd c hx.1, hx.2, Int.neg_zero]⟩

theorem peak_add (h : LocalAdd A f) (M : Maximum A f m) {x y : G}
    (hx : peak A f m x) (hy : A y) (hs : A (x + y)) : f y ≤ 0 := by
  have e := h hx.1 hy hs
  have := M.upper hs
  rw [hx.2] at e
  omega

theorem signs (c : Cayley A) (h : LocalAdd A f) : size (neg A f) = size (pos A f) := by
  refine Eq.trans ?_ (size_neg (pos A f))
  apply size_eq
  intro x
  constructor
  · rintro ⟨hx, hx'⟩
    exact ⟨c.symm hx, by rw [h.odd c hx]; omega⟩
  · rintro ⟨hx, hx'⟩
    have ha : A x := by simpa using c.symm hx
    rw [h.odd c ha] at hx'
    exact ⟨ha, by omega⟩

theorem split_signs (c : Cayley A) (h : LocalAdd A f) :
    size A = 2 * size (pos A f) + size (vanishing A f) := by
  have split : size A = size (fun x => (pos A f x ∨ neg A f x) ∨ vanishing A f x) := by
    apply size_eq
    intro x
    constructor
    · intro hx
      by_cases h₁ : 0 < f x
      · exact Or.inl (Or.inl ⟨hx, h₁⟩)
      by_cases h₂ : f x < 0
      · exact Or.inl (Or.inr ⟨hx, h₂⟩)
      exact Or.inr ⟨hx, by omega⟩
    · rintro ((hp | hn) | hz)
      · exact hp.1
      · exact hn.1
      · exact hz.1
  have dis₁ : ∀ x, ¬ (pos A f x ∧ neg A f x) := by
    rintro x ⟨⟨_, hx⟩, ⟨_, hx'⟩⟩
    omega
  have dis₂ : ∀ x, ¬ ((pos A f x ∨ neg A f x) ∧ vanishing A f x) := by
    rintro x ⟨(⟨_, hx⟩ | ⟨_, hx⟩), ⟨_, hx'⟩⟩ <;> omega
  rw [split, size_union dis₂, size_union dis₁, signs c h]
  omega

/-- Each counted pair starts negative or ends positive. -/
theorem overlap_cover (c : Cayley A) (h : LocalAdd A f) (M : Maximum A f m)
    {x : G} (hx : peak A f m x) : r A x ≤ 2 * size (pos A f) := by
  have cover : r A x ≤ size (neg A f) + size (fun y => pos A f (x + y)) := by
    apply size_cover
    rintro y ⟨hy, hs⟩
    by_cases lt : f y < 0
    · exact Or.inl ⟨hy, lt⟩
    have hm := M.positive
    exact Or.inr ⟨hs, by rw [h hx.1 hy hs, hx.2]; omega⟩
  rw [signs c h, size_translate] at cover
  omega

theorem positives (c : Cayley A) (h : LocalAdd A f) (b : Bound A)
    (M : Maximum A f m) : size (pos A f) = p A := by
  obtain ⟨x, hx⟩ := M.reaches
  have sub : r A x ≤ size (fun y => A y ∧ ¬ 0 < f y) := by
    apply size_le
    rintro y ⟨hy, hs⟩
    have := peak_add h M hx hy hs
    exact ⟨hy, by omega⟩
  have split : size (pos A f) + size (fun y => A y ∧ ¬ 0 < f y) = size A :=
    size_split A (fun y => 0 < f y)
  have floor : p A = (size A + 1) / 3 := rfl
  have := overlap_cover c h M hx
  have := b x hx.1
  omega

/-- All nonpositive summands fit at each maximum. -/
theorem admissible (c : Cayley A) (h : LocalAdd A f) (b : Bound A)
    (M : Maximum A f m) {x y : G} (hx : peak A f m x) (hy : A y) (le : f y ≤ 0) :
    A (x + y) := by
  have sub : ∀ a, (A a ∧ A (x + a)) → (A a ∧ ¬ 0 < f a) := by
    rintro a ⟨ha, hs⟩
    have := peak_add h M hx ha hs
    exact ⟨ha, by omega⟩
  have split : size (pos A f) + size (fun a => A a ∧ ¬ 0 < f a) = size A :=
    size_split A (fun a => 0 < f a)
  have rev : size (fun a => A a ∧ ¬ 0 < f a) ≤ r A x := by
    rw [positives c h b M] at split
    have := b x hx.1
    omega
  exact (full sub rev y ⟨hy, by omega⟩).2

theorem translate_zero (c : Cayley A) (h : LocalAdd A f) (b : Bound A)
    (M : Maximum A f m) {x z : G} (hx : peak A f m x) (hz : vanishing A f z) :
    peak A f m (x + z) := by
  have hs := admissible c h b M hx hz.1 (Int.le_of_eq hz.2)
  exact ⟨hs, by rw [h hx.1 hz.1 hs, hx.2, hz.2, Int.add_zero]⟩

theorem diff (c : Cayley A) (h : LocalAdd A f) (b : Bound A)
    (M : Maximum A f m) {x y : G} (hx : peak A f m x) (hy : peak A f m y) :
    vanishing A f (-x + y) := by
  have hm := M.positive
  have he : f (-x) = -m := by rw [h.odd c hx.1, hx.2]
  have hs := admissible c h b M hy (c.symm hx.1) (by omega)
  rw [add_comm]
  exact ⟨hs, by rw [h hy.1 (c.symm hx.1) hs, hy.2, he]; omega⟩

theorem peak_coset (c : Cayley A) (h : LocalAdd A f) (b : Bound A)
    (M : Maximum A f m) {x : G} (hx : peak A f m x) (y : G) :
    peak A f m y ↔ coset (vanishing A f) x y := by
  refine ⟨fun hy => diff c h b M hx hy, fun hy => ?_⟩
  simpa using translate_zero c h b M hx (z := -x + y) hy

theorem subgroup (c : Cayley A) (h : LocalAdd A f) (b : Bound A)
    (M : Maximum A f m) : Subgroup (vanishing A f) := by
  obtain ⟨x, hx⟩ := M.reaches
  refine ⟨⟨c.zero, h.zero c⟩, ?_, fun hz => vanishing_neg c h hz⟩
  intro y z hy hz
  have hs := translate_zero c h b M (translate_zero c h b M hx hy) hz
  rw [add_assoc] at hs
  simpa using diff c h b M hx hs

theorem size_peak (c : Cayley A) (h : LocalAdd A f) (b : Bound A)
    (M : Maximum A f m) : size (peak A f m) = size (vanishing A f) := by
  obtain ⟨x, hx⟩ := M.reaches
  exact (size_eq (peak_coset c h b M hx)).trans (size_translate (vanishing A f) (-x))

theorem count_lower (c : Cayley A) (h : LocalAdd A f) (b : Bound A)
    (M : Maximum A f m) : size (lower A f m) + size (vanishing A f) = p A := by
  have e : size (fun x => pos A f x ∧ ¬ f x < m) = size (peak A f m) := by
    apply size_eq
    intro x
    constructor
    · rintro ⟨⟨hx, _⟩, hn⟩
      have := M.upper hx
      exact ⟨hx, by omega⟩
    · rintro ⟨hx, e⟩
      have := M.positive
      exact ⟨⟨hx, by omega⟩, by omega⟩
  have s := size_split (pos A f) (fun x => f x < m)
  rw [e, size_peak c h b M, positives c h b M] at s
  exact s

theorem neg_coset (c : Cayley A) (h : LocalAdd A f) (x y : G) :
    coset (vanishing A f) x (-y) ↔ coset (vanishing A f) (-x) y := by
  unfold coset
  constructor
  · intro hy
    simpa [neg_sum] using vanishing_neg c h hy
  · intro hy
    simpa [neg_sum] using vanishing_neg c h hy

theorem three_cosets (c : Cayley A) (h : LocalAdd A f) (b : Bound A)
    (M : Maximum A f m) (lo : size (lower A f m) = 0) {x : G} (hx : peak A f m x) :
    ∀ y, A y ↔ vanishing A f y ∨ coset (vanishing A f) x y ∨ coset (vanishing A f) (-x) y := by
  have high {a : G} (ha : A a) (hp : 0 < f a) : peak A f m a := by
    have hn : ¬ f a < m := by
      intro lt
      have hs : 0 < size (lower A f m) := size_pos.mpr ⟨a, ⟨ha, hp⟩, lt⟩
      omega
    have := M.upper ha
    exact ⟨ha, by omega⟩
  intro y
  rw [← neg_coset c h, ← peak_coset c h b M hx, ← peak_coset c h b M hx]
  constructor
  · intro hy
    by_cases he : f y = 0
    · exact Or.inl ⟨hy, he⟩
    by_cases hp : 0 < f y
    · exact Or.inr (Or.inl (high hy hp))
    exact Or.inr (Or.inr (high (c.symm hy) (by rw [h.odd c hy]; omega)))
  · rintro (hz | hp | hn)
    · exact hz.1
    · exact hp.1
    · simpa using c.symm hn.1

theorem no_short_quotient (c : Cayley A) (h : LocalAdd A f) (b : Bound A)
    (M : Maximum A f m) {x : G} (hx : peak A f m x) :
    ∀ n, 0 < n → n < 4 → ¬vanishing A f (times x n) := by
  have hm := M.positive
  have hxm := hx.2
  have hd : ¬ A (x+x) := fun hs => by
    have := peak_add h M hx hx.1 hs
    omega
  intro n hn hl
  have cases : n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases cases with rfl | rfl | rfl <;> simp only [times_succ, times_zero, zero_add]
  · rintro ⟨_, he⟩
    omega
  · exact fun hz => hd hz.1
  · intro hz
    have he := (translate_zero c h b M hx (vanishing_neg c h hz)).1
    rw [neg_sum (x + x) x, add_comm (-(x + x)), add_neg_cancel] at he
    exact hd (by simpa using c.symm he)

theorem singleton {P : G → Prop} (hs : size P = 1) {x y : G} (hx : P x) (hy : P y) :
    x = y := by
  apply full (P := fun a => a = y) (Q := P) _ _ x hx
  · rintro _ rfl
    exact hy
  · rw [size_one, hs]
    exact Nat.le_refl _

/-- If just one positive point lies below the maximum, subtracting it from any
maximiser gives the same point. -/
theorem only_peak (c : Cayley A) (h : LocalAdd A f) (b : Bound A)
    (M : Maximum A f m) {y : G} (hy : lower A f m y) (lo : size (lower A f m) = 1)
    {x : G} (hx : peak A f m x) : x = y + y := by
  obtain ⟨⟨ha, hp⟩, ht⟩ := hy
  have hn := h.odd c ha
  have hs := admissible c h b M hx (c.symm ha) (by omega)
  have e := h hx.1 (c.symm ha) hs
  rw [hx.2] at e
  have hl : lower A f m (x + -y) := ⟨⟨hs, by omega⟩, by omega⟩
  have he := singleton lo hl ⟨⟨ha, hp⟩, ht⟩
  exact (show (x + -y) + y = x by rw [add_assoc, neg_add, add_zero]).symm.trans
    (congrArg (fun a => a + y) he)

theorem five_points (c : Cayley A) (h : LocalAdd A f) (b : Bound A)
    (M : Maximum A f m) {y : G} (hy : lower A f m y) (lo : size (lower A f m) = 1) :
    p A = 2 ∧ peak A f m (y + y) ∧
    ∀ a, A a ↔ a = 0 ∨ a = y ∨ a = -y ∨ a = y+y ∨ a = -(y+y) := by
  have unique : ∀ x, peak A f m x → x = y+y := fun _ hx => only_peak c h b M hy lo hx
  have hd : peak A f m (y+y) := by
    obtain ⟨x, hx⟩ := M.reaches
    exact (unique x hx) ▸ hx
  have hz : size (vanishing A f) = 1 := by
    have lt : size (peak A f m) ≤ size (fun x => x = y+y) := size_le unique
    rw [size_one, size_peak c h b M] at lt
    have zpos : 0 < size (vanishing A f) := size_pos.mpr ⟨0, c.zero, h.zero c⟩
    omega
  have cp := count_lower c h b M
  refine ⟨by omega, hd, ?_⟩
  have split {a : G} (ha : A a) (hp : 0 < f a) : a = y ∨ a = y+y := by
    have := M.upper ha
    by_cases he : f a = m
    · exact Or.inr (unique a ⟨ha, he⟩)
    exact Or.inl (singleton lo ⟨⟨ha, hp⟩, by omega⟩ hy)
  intro a
  constructor
  · intro ha
    by_cases ze : f a = 0
    · exact Or.inl (singleton hz ⟨ha, ze⟩ ⟨c.zero, h.zero c⟩)
    by_cases hp : 0 < f a
    · rcases split ha hp with e | e
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr (Or.inr (Or.inl e)))
    · rcases split (c.symm ha) (by rw [h.odd c ha]; omega) with e | e
      · exact Or.inr (Or.inr (Or.inl (by rw [← e, neg_neg])))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (by rw [← e, neg_neg]))))
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact c.zero
    · exact hy.1.1
    · exact c.symm hy.1.1
    · exact hd.1
    · exact c.symm hd.1

theorem no_short_square (c : Cayley A) (h : LocalAdd A f) (M : Maximum A f m)
    {y : G} (hy : pos A f y) (hd : peak A f m (y+y)) :
    ∀ n, 0 < n → n < 7 → times y n ≠ 0 := by
  have hp := hy.2
  have hq : 0 < f (y+y) := by rw [hd.2]; exact M.positive
  have hthree : ¬ A ((y+y)+y) := fun hs => by
    have := peak_add h M hd hy.1 hs
    omega
  have hfour : ¬ A ((y+y)+(y+y)) := fun hs => by
    have := peak_add h M hd hd.1 hs
    omega
  have finish {a : G} (ha : A a) : ((y+y)+(y+y))+a ≠ 0 := by
    intro he
    apply hfour
    have eq := congrArg (fun u => u + -a) he
    simp only [add_assoc ((y+y)+(y+y)), add_neg, add_zero, zero_add] at eq
    rw [eq]
    exact c.symm ha
  intro n hn hl
  have cases : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [times_succ, times_zero, zero_add]
  · intro he
    rw [he, h.zero c] at hp
    omega
  · intro he
    rw [he, h.zero c] at hq
    omega
  · exact fun he => hthree (he.symm ▸ c.zero)
  · rw [add_assoc (y+y) y y]
    exact fun he => hfour (he.symm ▸ c.zero)
  · rw [add_assoc (y+y) y y]
    exact finish hy.1
  · rw [add_assoc (y+y) y y, add_assoc ((y+y)+(y+y))]
    exact finish hd.1

end Trivial

open Trivial in
/-- The trivial character leaves either three consecutive cosets or five consecutive points. -/
theorem trivial_character (c : Cayley A) (b : Bound A) (h : LocalAdd A f)
    (hn : ∃ y, A y ∧ f y ≠ 0) :
    (size A = 3 * p A ∧ Subgroup (vanishing A f) ∧ size (vanishing A f) = p A ∧
      ∃ x, (∀ y, A y ↔ vanishing A f y ∨ coset (vanishing A f) x y ∨ coset (vanishing A f) (-x) y) ∧
        (∀ n, 0 < n → n < 4 → ¬ vanishing A f (times x n))) ∨
    (size A = 3 * p A - 1 ∧ p A = 2 ∧
      ∃ y, (∀ a, A a ↔ a = 0 ∨ a = y ∨ a = -y ∨ a = y+y ∨ a = -(y+y)) ∧
        (∀ n, 0 < n → n < 7 → times y n ≠ 0)) := by
  obtain ⟨m, M⟩ := maximum_exists c h hn
  have sign := split_signs c h
  rw [positives c h b M] at sign
  have small := count_lower c h b M
  have floor : p A = (size A + 1) / 3 := rfl
  by_cases lo : size (lower A f m) = 0
  · obtain ⟨x, hx⟩ := M.reaches
    exact Or.inl ⟨by omega, subgroup c h b M, by omega, x,
      three_cosets c h b M lo hx, no_short_quotient c h b M hx⟩
  · have one : size (lower A f m) = 1 := by omega
    obtain ⟨y, hy⟩ := size_pos.mp (show 0 < size (lower A f m) by omega)
    obtain ⟨two, hd, five⟩ := five_points c h b M hy one
    exact Or.inr ⟨by omega, two, y, five, no_short_square c h M hy.1 hd⟩

end FCH

namespace FCH

variable {G : Type} [Ab G]

theorem positive_period (x : G) : ∃ n, 0 < n ∧ times x n = 0 := by
  let P := fun a => ∃ n, times x n = a
  have step : ∀ a, P a → P (x + a) := by
    rintro a ⟨n, rfl⟩
    exact ⟨n+1, by rw [times_succ, add_comm]⟩
  have back : ∀ a, P (x + a) → P a := full step (Nat.le_of_eq (size_translate P x))
  obtain ⟨n, hn⟩ := back (-x) ⟨0, by rw [times_zero, add_neg]⟩
  exact ⟨n+1, by omega, by rw [times_succ, hn, neg_add]⟩

/-- Summing around the orbit of a step rules out a vertex potential. -/
theorem LocalAdd.nonexact {A : G → Prop} {f : G → Int} (h : LocalAdd A f) (c : Cayley A)
    (hn : ∃ y, A y ∧ f y ≠ 0) :
    ¬ ∃ u : G → Int, ∀ a y, A y → y ≠ 0 → f y = u (a+y) - u a := by
  rintro ⟨u, du⟩
  obtain ⟨y, hy, ne⟩ := hn
  have nz : y ≠ 0 := by rintro rfl; exact ne (h.zero c)
  have step (n : Nat) : u (times y n) = u 0 + (n : Int) * f y := by
    induction n with
    | zero => simp
    | succ n ih =>
      have := du (times y n) y hy nz
      rw [times_succ]
      change u (times y n + y) = u 0 + ((n : Int) + 1) * f y
      rw [Int.add_mul, Int.one_mul]
      omega
  obtain ⟨n, hp, period⟩ := positive_period y
  have e := step n
  rw [period] at e
  have prod : (n : Int) * f y = 0 := by omega
  exact ne ((Int.mul_eq_zero.mp prod).resolve_left (by omega))

/-- The closed radius-r neighbourhood at zero, pulled back along the quotient by Z. -/
def Arc (A Z : G → Prop) (x : G) (radius : Nat) : Prop :=
  ∀ a, A a ↔ ∃ k, k ≤ radius ∧ (coset Z (times x k) a ∨ coset Z (-(times x k)) a)

/-- Distance at most radius in an undirected cycle, including equal residues. -/
def Near (len radius i j : Nat) : Prop :=
  ∃ k, k ≤ radius ∧ ((i+k) % len = j ∨ (j+k) % len = i)

/-- The fibres partition the vertices. Distinct vertices are adjacent precisely when
their residues agree or are within the given radius on the cycle. -/
structure CycleCover (A Z : G → Prop) (x : G) (radius len : Nat) : Prop where
  positive : 0 < len
  period : Z (times x len)
  cardinality : ∀ i, size (coset Z (times x i)) = size Z
  covers : ∀ a, ∃ i, i < len ∧ coset Z (times x i) a
  unique : ∀ {i j a}, i < len → j < len → coset Z (times x i) a → coset Z (times x j) a → i = j
  incidence : ∀ {i j a b}, i < len → j < len → coset Z (times x i) a → coset Z (times x j) b →
    (A (-a+b) ↔ Near len radius i j)

namespace Cyclic

variable {A Z : G → Prop} {x : G} {l r : Nat}

theorem first_return (s : Subgroup Z) (x : G) :
    ∃ l, 0 < l ∧ Z (times x l) ∧ ∀ i, 0 < i → i < l → ¬ Z (times x i) := by
  obtain ⟨n, hn, e⟩ := positive_period x
  have hz : Z (times x n) := by rw [e]; exact s.zero
  clear e
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases small : ∃ i, 0 < i ∧ i < n ∧ Z (times x i)
    · obtain ⟨i, hi, lt, hzi⟩ := small
      exact ih i lt hi hzi
    exact ⟨n, hn, hz, fun i hi lt hzi => small ⟨i, hi, lt, hzi⟩⟩

theorem times_plus (x : G) (i j : Nat) : times x (i+j) = times x i + times x j := by
  induction j with
  | zero => rw [Nat.add_zero, times_zero, add_zero]
  | succ j ih => rw [← Nat.add_assoc, times_succ, ih, times_succ, add_assoc]

theorem refl (s : Subgroup Z) (a : G) : coset Z a a := by
  unfold coset
  rw [neg_add]
  exact s.zero

theorem symm (s : Subgroup Z) {a b : G} (e : coset Z a b) : coset Z b a := by
  unfold coset at *
  simpa only [neg_sum, neg_neg, add_comm a] using s.neg e

theorem trans (s : Subgroup Z) {a b c : G} (u : coset Z a b) (v : coset Z b c) :
    coset Z a c := by
  unfold coset at *
  simpa only [add_assoc, add_neg_cancel] using s.add u v

theorem plus (s : Subgroup Z) {a b c d : G} (u : coset Z a b) (v : coset Z c d) :
    coset Z (a+c) (b+d) := by
  unfold coset at *
  rw [neg_sum, exchange]
  exact s.add u v

theorem reduce (s : Subgroup Z) (h : Z (times x l)) (i : Nat) :
    coset Z (times x (i % l)) (times x i) := by
  have multiple (n : Nat) : Z (times x (l*n)) := by
    induction n with
    | zero => rw [Nat.mul_zero, times_zero]; exact s.zero
    | succ n ih => rw [Nat.mul_succ, times_plus]; exact s.add ih h
  have e := times_plus x (i % l) (l * (i/l))
  rw [Nat.mod_add_div] at e
  unfold coset
  rw [e, neg_add_cancel]
  exact multiple _

theorem separate (s : Subgroup Z) (h : ∀ i, 0 < i → i < l → ¬ Z (times x i))
    {i j : Nat} {a : G} (hi : i < l) (hj : j < l)
    (ha : coset Z (times x i) a) (hb : coset Z (times x j) a) : i = j := by
  have no {u v : Nat} (hu : u < v) (hv : v < l)
      (he : coset Z (times x u) (times x v)) : False := by
    have e := times_plus x u (v-u)
    rw [Nat.add_sub_of_le (Nat.le_of_lt hu)] at e
    unfold coset at he
    rw [e, neg_add_cancel] at he
    exact h (v-u) (by omega) (by omega) he
  have notlt := fun lt : i < j => no lt hj (trans s ha (symm s hb))
  have notgt := fun lt : j < i => no lt hi (trans s hb (symm s ha))
  exact Nat.le_antisymm (Nat.le_of_not_lt notgt) (Nat.le_of_not_lt notlt)

theorem generate (c : Cayley A) (s : Subgroup Z) (arc : Arc A Z x r)
    (rl : r < l) (period : Z (times x l)) :
    ∀ a, ∃ i, i < l ∧ coset Z (times x i) a := by
  apply c.gen
  · exact ⟨0, by omega, refl s 0⟩
  · rintro a b ⟨i, _, ha⟩ hb
    obtain ⟨k, hk, hkb⟩ := (arc b).mp hb
    have index : ∃ j, coset Z (times x j) b := by
      rcases hkb with he | he
      · exact ⟨k, he⟩
      · refine ⟨l-k, trans s ?_ he⟩
        unfold coset
        rw [← neg_sum, ← times_plus, Nat.sub_add_cancel (show k ≤ l by omega)]
        exact s.neg period
    obtain ⟨j, hj⟩ := index
    refine ⟨(i+j) % l, Nat.mod_lt _ (by omega), trans s (reduce s period _) ?_⟩
    rw [times_plus]
    exact plus s ha hj

theorem advance (s : Subgroup Z) (lp : 0 < l) (period : Z (times x l))
    (first : ∀ n, 0 < n → n < l → ¬ Z (times x n))
    {i j : Nat} {a b : G} (hj : j < l) (ha : coset Z (times x i) a)
    (hb : coset Z (times x j) b) (k : Nat) :
    coset Z (times x k) (-a+b) ↔ (i+k) % l = j := by
  have base : coset Z (times x ((i+k) % l)) (a + times x k) := by
    refine trans s (reduce s period _) ?_
    rw [times_plus]
    exact plus s ha (refl s _)
  have eq : coset Z (times x k) (-a+b) ↔ coset Z (a + times x k) b := by
    unfold coset
    rw [neg_sum, add_comm (-a) (-(times x k)), add_assoc]
  rw [eq]
  constructor
  · intro he
    exact separate s first (Nat.mod_lt _ lp) hj (trans s base he) hb
  · intro he
    rw [he] at base
    exact trans s (symm s base) hb

theorem reverse (s : Subgroup Z) (a b y : G) :
    coset Z (-y) (-a+b) ↔ coset Z y (-b+a) := by
  have flip (v w u : G) (e : coset Z (-u) (-v+w)) : coset Z u (-w+v) := by
    unfold coset at *
    simpa only [neg_sum, neg_neg, add_comm v (-w)] using s.neg e
  exact ⟨flip a b y, fun h => by simpa using flip b a (-y) (by simpa using h)⟩

end Cyclic

variable {A Z : G → Prop} {x : G} {radius k : Nat}

open Cyclic in
theorem cyclic_cover (c : Cayley A) (s : Subgroup Z) (arc : Arc A Z x radius)
    (short : ∀ n, 0 < n → n < k → ¬ Z (times x n)) (rk : radius < k) :
    ∃ l, k ≤ l ∧ CycleCover A Z x radius l := by
  obtain ⟨l, lp, period, first⟩ := first_return s x
  have kl : k ≤ l := Nat.le_of_not_lt fun h => short l lp h period
  refine ⟨l, kl, lp, period, fun i => size_translate Z (-(times x i)),
    generate c s arc (by omega) period, ?_, ?_⟩
  · exact fun hi hj ha hb => separate s first hi hj ha hb
  · intro i j a b hi hj ha hb
    rw [arc]
    unfold Near
    simp only [Cyclic.reverse s a b, advance s lp period first hj ha hb,
      advance s lp period first hi hb ha]

theorem arc_one (shape : ∀ a, A a ↔ Z a ∨ coset Z x a ∨ coset Z (-x) a) :
    Arc A Z x 1 := by
  intro a
  rw [shape]
  constructor
  · rintro (hz | hp)
    · exact ⟨0, by omega, Or.inl (by simpa [coset] using hz)⟩
    · exact ⟨1, by omega, by simpa [times_succ] using hp⟩
  · rintro ⟨k, hk, u⟩
    have cases : k = 0 ∨ k = 1 := by omega
    rcases cases with rfl | rfl
    · exact Or.inl (by simpa [coset] using u)
    · exact Or.inr (by simpa [times_succ] using u)

theorem point_coset (a b : G) : coset (fun z => z = 0) a b ↔ b = a :=
  ⟨fun h => cancel (-a) (h.trans (neg_add a).symm), by rintro rfl; simp [coset]⟩

theorem arc_two (shape : ∀ a, A a ↔ a = 0 ∨ a = x ∨ a = -x ∨ a = x+x ∨ a = -(x+x)) :
    Arc A (fun z => z = 0) x 2 := by
  intro a
  rw [shape]
  simp only [point_coset]
  constructor
  · rintro (hz | hp | hn | hd)
    · exact ⟨0, by omega, Or.inl hz⟩
    · exact ⟨1, by omega, Or.inl (by simpa [times_succ] using hp)⟩
    · exact ⟨1, by omega, Or.inr (by simpa [times_succ] using hn)⟩
    · exact ⟨2, by omega, by simpa [times_succ] using hd⟩
  · rintro ⟨k, hk, u⟩
    have cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases cases with rfl | rfl | rfl
    · exact Or.inl (by simpa using u)
    · simp only [times_succ, times_zero, zero_add] at u
      exact Or.inr (u.elim Or.inl (fun e => Or.inr (Or.inl e)))
    · exact Or.inr (Or.inr (Or.inr (by simpa [times_succ] using u)))

open Trivial in
theorem trivial_cycle_cover {f : G → Int} (c : Cayley A) (b : Bound A) (h : LocalAdd A f)
    (hn : ∃ y, A y ∧ f y ≠ 0) :
    (size (vanishing A f) = p A ∧ ∃ x l, 4 ≤ l ∧ CycleCover A (vanishing A f) x 1 l) ∨
    (∃ y l, 7 ≤ l ∧ CycleCover A (fun z => z = 0) y 2 l) := by
  rcases trivial_character c b h hn with ⟨_, s, card, x, shape, short⟩ | ⟨_, _, y, shape, short⟩
  · exact Or.inl ⟨card, x, cyclic_cover c s (arc_one shape) short (by omega)⟩
  · have s : Subgroup (fun z : G => z = 0) := by
      refine ⟨rfl, ?_, ?_⟩
      · rintro _ _ rfl rfl
        exact zero_add _
      · rintro _ rfl
        exact neg_zero
    exact Or.inr ⟨y, cyclic_cover c s (arc_two shape) short (by omega)⟩

end FCH

namespace FCH

variable {G : Type} [Ab G] {K : Type} [Lean.Grind.Field K]

/-- Nontrivial multiplicative character of an additive group. -/
structure Character (χ : G → K) : Prop where
  unit : χ 0 = 1
  mul : ∀ x y, χ (x+y) = χ x * χ y
  nontrivial : ∃ x, χ x ≠ 1

def Twisted (A : G → Prop) (χ f : G → K) :=
  ∀ {x y}, A x → A y → A (x+y) → f (x+y) = f x + χ x * f y

def Principal (A : G → Prop) (χ f : G → K) :=
  ∃ a, ∀ x, A x → f x = (1 - χ x) * a

namespace Twist

def Z (A : G → Prop) (χ : G → K) (x : G) := A x ∧ χ x = 1
def active (A : G → Prop) (χ : G → K) (x : G) := A x ∧ χ x ≠ 1
def D (A : G → Prop) (χ f : G → K) (a : K) (x : G) :=
  active A χ x ∧ f x = (1 - χ x) * a
def block (A : G → Prop) (χ f : G → K) (a : K) (x : G) :=
  D A χ f a x ∨ Z A χ x

theorem ratio {x y a : K} (h : x ≠ 1) :
    y / (1-x) = a ↔ y = (1-x) * a := by grind

theorem swap_scalar {u v s t a : K} (ne : u ≠ 1)
    (e : s + u*t = t + v*s) (e' : s = (1-u)*a) : t = (1-v)*a := by grind

theorem inv_scalar {u v : K} (ne : u ≠ 1) (e : u * v = 1) : v ≠ 1 := by grind

theorem unit_scalar {u v : K} (e : u * v = 1) (h : u = 1) : v = 1 := by grind

theorem unit_mul {u v : K} (h : v = 1) : u * v = u := by grind

theorem swap_zero {u s t : K} (ne : u ≠ 1) (e : s + u*t = t + 1*s) : t = 0 := by grind

theorem iterate_step (n : Nat) (u : K) :
    u + 1 * (OfNat.ofNat n * u) = OfNat.ofNat (n+1) * u := by
  rw [Lean.Grind.Semiring.ofNat_succ n, Lean.Grind.Semiring.right_distrib,
    Lean.Grind.Semiring.one_mul, Lean.Grind.Semiring.one_mul, Lean.Grind.Semiring.add_comm]

theorem iterate_zero [Lean.Grind.IsCharP K 0] {n : Nat} (hn : 0 < n)
    {u : K} (h : OfNat.ofNat n * u = 0) : u = 0 := by
  have ne : (OfNat.ofNat n : K) ≠ 0 := by
    intro e
    have := (Lean.Grind.IsCharP.ofNat_ext_iff (α := K) 0 (x := n) (y := 0)).mp e
    simp at this
    omega
  grind

variable {A : G → Prop} {χ f : G → K} {a b : K} {x y : G}

omit [Ab G] in
theorem unique (h : D A χ f a x) (k : D A χ f b x) : a = b :=
  ((ratio h.1.2).mpr h.2).symm.trans ((ratio k.1.2).mpr k.2)

omit [Ab G] in
theorem part (h : active A χ x) : D A χ f (f x / (1-χ x)) x :=
  ⟨h, (ratio h.2).mp rfl⟩

theorem swap (t : Twisted A χ f) (hx : A x) (hy : A y) (hs : A (x+y)) :
    f x + χ x * f y = f y + χ y * f x := by
  rw [← t hx hy hs, add_comm x, t hy hx (by rw [add_comm]; exact hs)]

theorem pair (t : Twisted A χ f) (hx : D A χ f a x) (hy : A y) (hs : A (x+y)) :
    block A χ f a y := by
  by_cases e : χ y = 1
  · exact .inr ⟨hy,e⟩
  exact .inl ⟨⟨hy,e⟩,swap_scalar hx.1.2 (swap t hx.1.1 hy hs) hx.2⟩

theorem inv_mul (c : Character χ) (x : G) : χ x * χ (-x) = 1 := by
  rw [← c.mul, add_neg, c.unit]

theorem neg_class (g : Cayley A) (c : Character χ) (t : Twisted A χ f)
    (hx : D A χ f a x) : D A χ f a (-x) := by
  have h := g.symm hx.1.1
  exact ⟨⟨h, inv_scalar hx.1.2 (inv_mul c x)⟩,
    swap_scalar hx.1.2 (swap t hx.1.1 h (by simpa using g.zero)) hx.2⟩

theorem active_exists (g : Cayley A) (c : Character χ) : ∃ x, active A χ x := by
  apply Classical.byContradiction
  intro h
  obtain ⟨x,hx⟩ := c.nontrivial
  apply hx
  apply g.gen (fun y => χ y = 1) c.unit _ x
  intro y z hy hz
  have ez : χ z = 1 := Classical.byContradiction fun ne => h ⟨z,hz,ne⟩
  rw [c.mul, unit_mul ez, hy]

theorem endpoint (c : Character χ) (hx : active A χ x) (hy : A y) (hs : A (x+y)) :
    active A χ y ∨ active A χ (x+y) := by
  by_cases e : χ y = 1
  · exact .inr ⟨hs, by rw [c.mul, unit_mul e]; exact hx.2⟩
  exact .inl ⟨hy,e⟩

theorem active_lower (g : Cayley A) (c : Character χ) (w : Bound A) :
    p A ≤ size (active A χ) := by
  obtain ⟨u,hu⟩ := active_exists g c
  have le : r A u ≤ size (active A χ) + size (fun y => active A χ (u+y)) :=
    size_cover fun _ h => endpoint c hu h.1 h.2
  rw [size_translate] at le
  have := w u hu.1
  unfold p at *
  omega

theorem Z_count (A : G → Prop) (χ : G → K) :
    size (Z A χ) + size (active A χ) = size A :=
  size_split A (fun x => χ x = 1)

theorem f_zero (g : Cayley A) (c : Character χ) (t : Twisted A χ f) : f 0 = 0 := by
  have h := t g.zero g.zero (by simpa using g.zero)
  rw [zero_add,c.unit] at h
  grind

theorem vanish [Lean.Grind.IsCharP K 0] (g : Cayley A) (c : Character χ)
    (t : Twisted A χ f) (w : Bound A) {z : G} (hz : Z A χ z) : f z = 0 := by
  by_cases ha : ∃ y, active A χ y ∧ A (z+y)
  · obtain ⟨y,hy,hs⟩ := ha
    have e := swap t hy.1 hz.1 (by rw [add_comm]; exact hs)
    rw [hz.2] at e
    exact swap_zero hy.2 e
  have sub : ∀ y, (A y ∧ A (z+y)) → Z A χ y := by
    intro y h
    exact ⟨h.1,Classical.byContradiction fun ne => ha ⟨y,⟨h.1,ne⟩,h.2⟩⟩
  have le : size (Z A χ) ≤ r A z := by
    have := w z hz.1
    have := active_lower g c w
    have := Z_count A χ
    omega
  have keep := full sub le
  have iter (n : Nat) : Z A χ (times z n) ∧ f (times z n) = OfNat.ofNat n * f z := by
    induction n with
    | zero =>
      rw [times_zero, f_zero g c t]
      exact ⟨⟨g.zero,c.unit⟩,by grind⟩
    | succ n ih =>
      rw [times_succ,add_comm]
      have hs := (keep _ ih.1).2
      refine ⟨⟨hs,?_⟩,?_⟩
      · rw [c.mul, unit_mul ih.1.2, hz.2]
      · rw [t hz.1 ih.1.1 hs, hz.2, ih.2, iterate_step]
  obtain ⟨n,hn,e⟩ := positive_period z
  apply iterate_zero hn
  rw [← (iter n).2, e, f_zero g c t]

theorem block_count (A : G → Prop) (χ f : G → K) (a : K) :
    size (block A χ f a) = size (D A χ f a) + size (Z A χ) :=
  size_union fun _ h => h.1.1.2 h.2.2

theorem overlap_bounds (g : Cayley A) (c : Character χ) (t : Twisted A χ f)
    (w : Bound A) (hx : D A χ f a x) :
    size A - p A ≤ r A x ∧
    r A x ≤ min (2 * size (D A χ f a)) (size (D A χ f a) + size (Z A χ)) := by
  have first : ∀ y, A y ∧ A (x+y) → block A χ f a y :=
    fun _ h => pair t hx h.1 h.2
  have le : r A x ≤ size (block A χ f a) := size_le first
  rw [block_count] at le
  have dbl : r A x ≤ size (D A χ f a) + size (fun y => D A χ f a (x+y)) := by
    apply size_cover
    intro y h
    rcases first y h with d | z
    · exact .inl d
    have ac := (endpoint c hx.1 h.1 h.2).resolve_left (fun k => k.2 z.2)
    have res := pair t (neg_class g c t hx) h.2 (by simpa using h.1)
    exact .inr (res.resolve_right fun k => ac.2 k.2)
  rw [size_translate] at dbl
  exact ⟨w x hx.1.1, by omega⟩

theorem large (g : Cayley A) (c : Character χ) (t : Twisted A χ f)
    (w : Bound A) (hx : D A χ f a x) :
    p A ≤ size (D A χ f a) ∧ size (active A χ) ≤ size (D A χ f a) + p A := by
  obtain ⟨lo,hi⟩ := overlap_bounds g c t w hx
  have := Z_count A χ
  unfold p at *
  omega

theorem second [Lean.Grind.IsCharP K 0] (g : Cayley A) (c : Character χ)
    (t : Twisted A χ f) (w : Bound A) (ne : ¬ Principal A χ f) (a : K) :
    ∃ b y, a ≠ b ∧ D A χ f b y := by
  apply Classical.byContradiction
  intro h
  apply ne
  refine ⟨a, fun u hu => ?_⟩
  by_cases e : χ u = 1
  · rw [vanish g c t w ⟨hu,e⟩, e]
    grind
  have d := part (f := f) (show active A χ u from ⟨hu,e⟩)
  have k : a = f u / (1-χ u) := Classical.byContradiction (fun n => h ⟨_,u,n,d⟩)
  exact (ratio e).mp k.symm

structure TwoClasses (A : G → Prop) (χ f : G → K) (a b : K) : Prop where
  distinct : a ≠ b
  left : size (D A χ f a) = p A
  right : size (D A χ f b) = p A
  classes : ∀ x, active A χ x ↔ D A χ f a x ∨ D A χ f b x
  count : size (active A χ) = 2 * p A
  lower : size (Z A χ) = p A ∨ size (Z A χ) + 1 = p A
  first : ∃ x, D A χ f a x
  other : ∃ x, D A χ f b x

theorem two [Lean.Grind.IsCharP K 0] (g : Cayley A) (c : Character χ)
    (t : Twisted A χ f) (w : Bound A) (ne : ¬ Principal A χ f) :
    ∃ a b, TwoClasses A χ f a b := by
  obtain ⟨x,hx⟩ := active_exists g c
  let a := f x / (1-χ x)
  have ha : D A χ f a x := part hx
  obtain ⟨b,y,ab,hb⟩ := second g c t w ne a
  obtain ⟨la,ua⟩ := large g c t w ha
  obtain ⟨lb,ub⟩ := large g c t w hb
  let U := fun z => D A χ f a z ∨ D A χ f b z
  have sub : ∀ z, U z → active A χ z := fun _ h => h.elim And.left And.left
  have e : size U = size (D A χ f a) + size (D A χ f b) :=
    size_union fun _ h => ab (unique h.1 h.2)
  have u := size_le sub
  have hq := Z_count A χ
  obtain ⟨lo,hi⟩ := overlap_bounds g c t w ha
  refine ⟨a,b,ab,by omega,by omega,fun z => ⟨full sub (by omega) z,sub z⟩,by omega,
    ?_,⟨x,ha⟩,⟨y,hb⟩⟩
  unfold p at *
  omega

theorem preserve (g : Cayley A) (c : Character χ) (t : Twisted A χ f)
    (w : Bound A) (sz : size (D A χ f a) = p A) (ac : size (active A χ) = 2*p A)
    (hx : D A χ f a x) (hy : block A χ f a y) : block A χ f a (x+y) := by
  have sub : ∀ v, A v ∧ A (x+v) → block A χ f a v :=
    fun _ h => pair t hx h.1 h.2
  have le : size (block A χ f a) ≤ r A x := by
    rw [block_count]
    have := Z_count A χ
    have := w x hx.1.1
    omega
  obtain ⟨h,hs⟩ := full sub le y hy
  exact pair t (neg_class g c t hx) hs (by simpa using h)

theorem subgroup (g : Cayley A) (c : Character χ) (t : Twisted A χ f)
    (w : Bound A) (sz : size (D A χ f a) = p A) (ac : size (active A χ) = 2*p A)
    (hu : D A χ f a x) : Subgroup (block A χ f a) := by
  refine ⟨.inr ⟨g.zero,c.unit⟩,?_,?_⟩
  · intro v y hv hy
    rcases hv with d | z
    · exact preserve g c t w sz ac d hy
    have ux := preserve g c t w sz ac hu (Or.inr z)
    have hd := ux.resolve_right (fun e => hu.1.2 (by
      have k := e.2
      rw [c.mul,unit_mul z.2] at k
      exact k))
    have k := preserve g c t w sz ac (neg_class g c t hu) (preserve g c t w sz ac hd hy)
    rwa [add_assoc x, neg_add_cancel] at k
  · rintro v (d|z)
    · exact .inl (neg_class g c t d)
    exact .inr ⟨g.symm z.1, unit_scalar (inv_mul c v) z.2⟩

end Twist
end FCH

namespace FCH

variable {G : Type} [Ab G] {A H J B U : G → Prop} {n : Nat}

/-- Representatives of H modulo B, with indices below n. -/
structure Axis (H B : G → Prop) (n : Nat) (v : Nat → G) : Prop where
  mem : ∀ i, i < n → H (v i)
  covers : ∀ x, H x → ∃ i, i < n ∧ coset B (v i) x
  distinct : ∀ i j, i < n → j < n → coset B (v i) (v j) → i = j

/-- A square array of cosets of B. Equal row or column gives closed adjacency. -/
structure Grid (A B : G → Prop) (n : Nat) (v w : Nat → G) : Prop where
  card : ∀ i j, size (coset B (v i + w j)) = size B
  covers : ∀ x, ∃ i j, i < n ∧ j < n ∧ coset B (v i + w j) x
  unique : ∀ i j k l x, i < n → j < n → k < n → l < n →
    coset B (v i + w j) x → coset B (v k + w l) x → i = k ∧ j = l
  incidence : ∀ i j k l x y, i < n → j < n → k < n → l < n →
    coset B (v i + w j) x → coset B (v k + w l) y →
    (A (-x+y) ↔ i = k ∨ j = l)

namespace QuotientGrid

theorem inside (h : Subgroup H) (incl : ∀ z, B z → H z) {x y : G} (hx : H x)
    (e : coset B x y) : H y := by
  simpa using h.add hx (incl _ e)

theorem axis (h : Subgroup H) (s : Subgroup B) (part : ∀ x, H x ↔ U x ∨ B x)
    (disj : ∀ x, U x → ¬ B x) (ne : ∃ x, U x)
    (limit : size B = size U ∨ size B + 1 = size U) :
    (size B = size U ∧ ∃ v, Axis H B 2 v) ∨
    (size B = 1 ∧ size U = 2 ∧ ∃ v, Axis H B 3 v) := by
  obtain ⟨x,hx⟩ := ne
  have incl : ∀ z, B z → H z := fun z hz => (part z).mpr (.inr hz)
  have fromU : ∀ u, U u → H u := fun u hu => (part u).mpr (.inl hu)
  have sub {v : G} (hv : U v) (z : G) (hz : coset B v z) : U z := by
    have hz' := inside h incl (fromU v hv) hz
    exact ((part z).mp hz').resolve_right fun bz =>
      disj v hv (inside s (B := B) (fun _ a => a) bz (Cyclic.symm s hz))
  have card (v : G) : size (coset B v) = size B := size_translate B (-v)
  have d0 {v : G} (hv : U v) : ¬ coset B 0 v := by simpa [coset] using disj _ hv
  have d1 {v : G} (hv : U v) : ¬ coset B v 0 := fun e => d0 hv (Cyclic.symm s e)
  by_cases e : size B = size U
  · have eq := full (sub hx) (by rw [card,e]; exact Nat.le_refl _)
    refine .inl ⟨e, (fun i => if i = 0 then 0 else x), ?_, ?_, ?_⟩
    · intro i _
      split
      · exact h.zero
      exact fromU x hx
    · intro z hz
      rcases (part z).mp hz with u | b
      · exact ⟨1,by omega,eq z u⟩
      · exact ⟨0,by omega,by simpa [coset] using b⟩
    · intro i j hi hj he
      split at he <;> split at he
      · omega
      · exact False.elim (d0 hx he)
      · exact False.elim (d1 hx he)
      · omega
  have gap := limit.resolve_left e
  have missing : ∃ y, U y ∧ ¬ coset B x y := by
    apply Classical.byContradiction
    intro none
    have sub' : ∀ y, U y → coset B x y :=
      fun y hy => Classical.byContradiction fun k => none ⟨y,hy,k⟩
    have l := size_le sub'
    rw [card] at l
    omega
  obtain ⟨y,hy,dxy⟩ := missing
  have dyx : ¬ coset B y x := fun u => dxy (Cyclic.symm s u)
  let W := fun z => coset B x z ∨ coset B y z
  have double : size W = size (coset B x) + size (coset B y) :=
    size_union fun _ a => dxy (Cyclic.trans s a.1 (Cyclic.symm s a.2))
  rw [card,card] at double
  have both : ∀ z, W z → U z := fun z u => u.elim (sub hx z) (sub hy z)
  have le := size_le both
  have pos : 0 < size B := size_pos.mpr ⟨0,s.zero⟩
  have eq := full both (by omega)
  refine .inr ⟨by omega,by omega,(fun i => if i = 0 then 0 else if i = 1 then x else y),
    ?_,?_,?_⟩
  · intro i _
    split
    · exact h.zero
    split
    · exact fromU x hx
    exact fromU y hy
  · intro z hz
    rcases (part z).mp hz with u | b
    · rcases eq z u with l | r
      · exact ⟨1,by omega,l⟩
      exact ⟨2,by omega,r⟩
    exact ⟨0,by omega,by simpa [coset] using b⟩
  · intro i j hi hj he
    have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hi' with rfl | rfl | rfl <;> rcases hj' with rfl | rfl | rfl
    · rfl
    · exact False.elim (d0 hx he)
    · exact False.elim (d0 hy he)
    · exact False.elim (d1 hx he)
    · rfl
    · exact False.elim (dxy he)
    · exact False.elim (d1 hy he)
    · exact False.elim (dyx he)
    · rfl

theorem generate (g : Cayley A) (h : Subgroup H) (j : Subgroup J)
    (union : ∀ x, A x ↔ H x ∨ J x) : ∀ x, ∃ a b, H a ∧ J b ∧ x = a+b := by
  apply g.gen
  · exact ⟨0,0,h.zero,j.zero,(zero_add _).symm⟩
  · rintro _ y ⟨a,b,ha,hb,rfl⟩ hy
    rcases (union y).mp hy with l | r
    · exact ⟨a+y,b,h.add ha l,hb,by rw [add_assoc,add_comm b,add_assoc]⟩
    exact ⟨a,b+y,ha,j.add hb r,add_assoc _ _ _⟩

theorem coord {v w : Nat → G} (h : Subgroup H) (j : Subgroup J)
    (meet : ∀ a, B a ↔ H a ∧ J a) (u : Axis H B n v) (t : Axis J B n w)
    {i a k b : Nat} {x y : G} (hi : i < n) (ha : a < n) (hk : k < n) (hb : b < n)
    (hx : coset B (v i + w a) x) (hy : coset B (v k + w b) y) :
    J (-x+y) ↔ i = k := by
  have aux {l m : Nat} {z : G} (hm : m < n) (hz : coset B (v l + w m) z) :
      coset J (v l) z := by
    have u' : coset J (v l + w m) z := ((meet _).mp hz).2
    apply Cyclic.trans j _ u'
    simpa [coset] using t.mem m hm
  have xx := aux ha hx
  have yy := aux hb hy
  constructor
  · intro e
    exact u.distinct i k hi hk ((meet _).mpr
      ⟨h.add (h.neg (u.mem i hi)) (u.mem k hk),
       Cyclic.trans j (Cyclic.trans j xx e) (Cyclic.symm j yy)⟩)
  · rintro rfl
    exact Cyclic.trans j (Cyclic.symm j xx) yy

theorem grid {v w : Nat → G} (g : Cayley A) (h : Subgroup H) (j : Subgroup J)
    (s : Subgroup B) (union : ∀ x, A x ↔ H x ∨ J x) (meet : ∀ x, B x ↔ H x ∧ J x)
    (u : Axis H B n v) (t : Axis J B n w) : Grid A B n v w := by
  have rev : ∀ x, B x ↔ J x ∧ H x := fun x => (meet x).trans And.comm
  have flip {i a : Nat} {x : G} (e : coset B (v i + w a) x) :
      coset B (w a + v i) x := by rw [add_comm]; exact e
  refine ⟨fun i a => size_translate B (-(v i + w a)),?_,?_,?_⟩
  · intro x
    obtain ⟨y,z,hy,hz,rfl⟩ := generate g h j union x
    obtain ⟨i,hi,yi⟩ := u.covers _ hy
    obtain ⟨a,ha,za⟩ := t.covers _ hz
    exact ⟨i,a,hi,ha,Cyclic.plus s yi za⟩
  · intro i a k b x hi ha hk hb hx hy
    exact ⟨(coord h j meet u t hi ha hk hb hx hy).mp (Cyclic.refl j _),
      (coord j h rev t u ha hi hb hk (flip hx) (flip hy)).mp (Cyclic.refl h _)⟩
  · intro i a k b x y hi ha hk hb hx hy
    rw [union, coord h j meet u t hi ha hk hb hx hy,
      coord j h rev t u ha hi hb hk (flip hx) (flip hy), Or.comm]

end QuotientGrid

namespace Twist
variable {K : Type} [Lean.Grind.Field K] {χ f : G → K} {a b : K}

theorem meet (two : TwoClasses A χ f a b) (x : G) :
    Z A χ x ↔ block A χ f a x ∧ block A χ f b x := by
  refine ⟨fun hz => ⟨.inr hz,.inr hz⟩,?_⟩
  rintro ⟨(ha | z), hb⟩
  · exact hb.elim (fun d => False.elim (two.distinct (unique ha d))) id
  exact z

theorem union (two : TwoClasses A χ f a b) (x : G) :
    A x ↔ block A χ f a x ∨ block A χ f b x := by
  constructor
  · intro hx
    by_cases e : χ x = 1
    · exact .inl (.inr ⟨hx,e⟩)
    exact ((two.classes x).mp ⟨hx,e⟩).elim (fun d => .inl (.inl d)) (fun d => .inr (.inl d))
  · rintro ((d | z) | (d | z))
    · exact d.1.1
    · exact z.1
    · exact d.1.1
    · exact z.1

theorem inter_subgroup (l : Subgroup H) (r : Subgroup J) (i : ∀ x, B x ↔ H x ∧ J x) :
    Subgroup B := by
  refine ⟨(i 0).mpr ⟨l.zero,r.zero⟩,?_,?_⟩
  · intro x y hx hy
    obtain ⟨a₁,a₂⟩ := (i x).mp hx
    obtain ⟨b₁,b₂⟩ := (i y).mp hy
    exact (i _).mpr ⟨l.add a₁ b₁,r.add a₂ b₂⟩
  · intro x hx
    obtain ⟨a₁,a₂⟩ := (i x).mp hx
    exact (i _).mpr ⟨l.neg a₁,r.neg a₂⟩

def Presentation (A H J B : G → Prop) (n : Nat) : Prop :=
  ∃ v w, Axis H B n v ∧ Axis J B n w ∧ Grid A B n v w

structure Classification (A : G → Prop) (χ f : G → K) (a b : K) : Prop where
  two : TwoClasses A χ f a b
  left : Subgroup (block A χ f a)
  right : Subgroup (block A χ f b)
  common : Subgroup (Z A χ)
  intersect : ∀ x, Z A χ x ↔ block A χ f a x ∧ block A χ f b x
  generates : ∀ x, ∃ u v, block A χ f a u ∧ block A χ f b v ∧ x = u+v
  divides : size (Z A χ) ∣ p A
  shape :
    (size (Z A χ) = p A ∧ Presentation A (block A χ f a) (block A χ f b) (Z A χ) 2) ∨
    (size (Z A χ) = 1 ∧ p A = 2 ∧ Presentation A (block A χ f a) (block A χ f b) (Z A χ) 3)

theorem classify (g : Cayley A) (c : Character χ) (t : Twisted A χ f) (w : Bound A)
    (tw : TwoClasses A χ f a b) : Classification A χ f a b := by
  have l := subgroup g c t w tw.left tw.count tw.first.choose_spec
  have r := subgroup g c t w tw.right tw.count tw.other.choose_spec
  have s := inter_subgroup l r (meet tw)
  have axes (u : K) (h : Subgroup (block A χ f u)) (sz : size (D A χ f u) = p A)
      (ne : ∃ x, D A χ f u x) :
      (size (Z A χ) = p A ∧ ∃ v, Axis (block A χ f u) (Z A χ) 2 v) ∨
      (size (Z A χ) = 1 ∧ p A = 2 ∧ ∃ v, Axis (block A χ f u) (Z A χ) 3 v) := by
    rw [← sz]
    exact QuotientGrid.axis h s (fun _ => Iff.rfl) (fun _ hd hz => hd.1.2 hz.2)
      ne (by rw [sz]; exact tw.lower)
  have shape :
      (size (Z A χ) = p A ∧ Presentation A (block A χ f a) (block A χ f b) (Z A χ) 2) ∨
      (size (Z A χ) = 1 ∧ p A = 2 ∧ Presentation A (block A χ f a) (block A χ f b) (Z A χ) 3) := by
    rcases axes a l tw.left tw.first with ⟨le,v,hv⟩ | ⟨lz,lp,v,hv⟩ <;>
      rcases axes b r tw.right tw.other with ⟨re,u,hu⟩ | ⟨rz,rp,u,hu⟩
    · exact .inl ⟨le,v,u,hv,hu,QuotientGrid.grid g l r s (union tw) (meet tw) hv hu⟩
    · omega
    · omega
    · exact .inr ⟨lz,lp,v,u,hv,hu,QuotientGrid.grid g l r s (union tw) (meet tw) hv hu⟩
  refine ⟨tw,l,r,s,meet tw,QuotientGrid.generate g l r (union tw),?_,shape⟩
  rcases shape with ⟨e,_⟩ | ⟨e,_⟩
  · rw [e]
    exact Nat.dvd_refl _
  rw [e]
  exact Nat.one_dvd _

end Twist

open Twist in
theorem nontrivial_character {K : Type} [Lean.Grind.Field K] [Lean.Grind.IsCharP K 0]
    {χ f : G → K} (g : Cayley A) (c : Character χ) (t : Twisted A χ f)
    (w : Bound A) (ne : ¬ Principal A χ f) :
    p A ≤ size (active A χ) ∧
    (∀ z, Z A χ z → f z = 0) ∧
    (∀ a x, D A χ f a x → size A - p A ≤ r A x ∧
      r A x ≤ min (2 * size (D A χ f a)) (size (D A χ f a) + size (Z A χ))) ∧
    ∃ a b, Classification A χ f a b := by
  obtain ⟨a,b,tw⟩ := two g c t w ne
  exact ⟨active_lower g c w,fun _ => vanish g c t w,fun _ _ => overlap_bounds g c t w,
    a,b,classify g c t w tw⟩

end FCH

namespace Sharpness

/- The count is certified by a list without repeated vertices. -/
def Size {V : Type} (P : V → Prop) (n : Nat) : Prop :=
  ∃ l : List V, l.Nodup ∧ l.length = n ∧ ∀ v, v ∈ l ↔ P v

variable {V W : Type} {n t r : Nat}

theorem Size.congr {P Q : V → Prop} (h : Size P n) (e : ∀ v, P v ↔ Q v) :
    Size Q n := by
  obtain ⟨l, hd, hl, hm⟩ := h
  exact ⟨l, hd, hl, fun v => (hm v).trans (e v)⟩

theorem Size.remove [DecidableEq V] {P : V → Prop} (h : Size P n)
    {x : V} (hx : P x) : Size (fun v => v ≠ x ∧ P v) (n - 1) := by
  obtain ⟨l, hd, hl, hm⟩ := h
  refine ⟨l.erase x, hd.erase x, ?_, fun v => hd.mem_erase_iff.trans ?_⟩
  · rw [List.length_erase_of_mem ((hm x).mpr hx), hl]
  · rw [hm]

theorem injective_map {l : List V} (h : l.Nodup) {f : V → W}
    (hf : Function.Injective f) : (l.map f).Nodup :=
  List.pairwise_map.mpr (List.Pairwise.imp (fun heq => fun h' => heq (hf h')) h)

def fibres (l : List V) (t : Nat) : List (V × Fin t) :=
  l.flatMap fun v => (List.finRange t).map fun i => (v, i)

theorem fibres_mem {l : List V} (x : V × Fin t) : x ∈ fibres l t ↔ x.1 ∈ l := by
  simp only [fibres, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro ⟨v, hv, i, rfl⟩
    exact hv
  · intro h
    exact ⟨x.1, h, x.2, rfl⟩

theorem fibres_count (l : List V) (t : Nat) (h : l.Nodup) :
    (fibres l t).Nodup ∧ (fibres l t).length = l.length * t := by
  induction l with
  | nil => simp [fibres]
  | cons v l ih =>
    obtain ⟨hv, hd⟩ := List.nodup_cons.mp h
    obtain ⟨hd', hl'⟩ := ih hd
    change ((List.finRange t).map (fun i => (v, i)) ++ fibres l t).Nodup ∧
      ((List.finRange t).map (fun i => (v, i)) ++ fibres l t).length = (v :: l).length * t
    constructor
    · refine List.nodup_append.mpr ⟨injective_map (List.nodup_finRange t) ?_, hd', ?_⟩
      · exact fun _ _ h' => congrArg Prod.snd h'
      · intro x hx y hy hxy
        obtain ⟨i, _, hi⟩ := List.mem_map.mp hx
        subst x y
        exact hv ((fibres_mem _).mp hy)
    · simp only [List.length_append, List.length_map, List.length_finRange, hl',
        List.length_cons, Nat.succ_mul]
      omega

def EdgeF (E : V → V → Prop) (x y : V) (k : Int) : Prop :=
  ∃ d c : Nat, Size (E x) d ∧ Size (fun z => E x z ∧ E y z) c ∧ forman d c = k

def Minimum (E : V → V → Prop) (k : Int) : Prop :=
  (∀ x y, E x y → ∃ f, EdgeF E x y f ∧ k ≤ f) ∧ ∃ x y, E x y ∧ EdgeF E x y k

/- distance a b is the forward distance from a to b around the cycle. -/
def distance (a b : Fin n) : Nat :=
  if a.val ≤ b.val then b.val - a.val else n + b.val - a.val

theorem distance_zero (x : Fin n) : distance x x = 0 := by simp [distance]

abbrev arc (r : Nat) (x y : Fin n) : Prop := distance x y ≤ r ∨ distance y x ≤ r

def cyclic (r : Nat) (x y : Fin n × Fin t) : Prop := x ≠ y ∧ arc r x.1 y.1

def retreat (x : Fin n) (r : Nat) (hr : r < n) : Fin n :=
  ⟨if r ≤ x.val then x.val - r else n + x.val - r, by split <;> omega⟩

def advance (x : Fin n) (h : r < n) (k : Fin (r + 1)) : Fin n :=
  ⟨if x.val + k.val < n then x.val + k.val else x.val + k.val - n, by split <;> omega⟩

theorem advance_distance (x : Fin n) (h : r < n) (k : Fin (r + 1)) :
    distance x (advance x h k) = k.val := by
  unfold distance advance
  simp only
  split <;> split <;> omega

theorem arc_count (x : Fin n) (h : r < n) (t : Nat) :
    Size (fun v : Fin n × Fin t => distance x v.1 ≤ r) ((r+1)*t) := by
  let l := (List.finRange (r+1)).map (advance x h)
  have hd : l.Nodup := by
    apply injective_map (List.nodup_finRange (r+1))
    intro a b e
    apply Fin.ext
    rw [← advance_distance x h a, ← advance_distance x h b, e]
  obtain ⟨nd, len⟩ := fibres_count l t hd
  refine ⟨_, nd, ?_, ?_⟩
  · simp [len, l]
  intro v
  rw [fibres_mem, List.mem_map]
  constructor
  · rintro ⟨k, _, e⟩
    rw [← e, advance_distance]
    omega
  · intro hv
    let k : Fin (r+1) := ⟨distance x v.1, by omega⟩
    refine ⟨k, List.mem_finRange k, ?_⟩
    have he : distance x (advance x h k) = distance x v.1 := advance_distance x h k
    apply Fin.ext
    unfold distance at he
    split at he <;> split at he <;> omega

/- If 3r < n then the common closed neighbourhood is one uninterrupted arc. -/
theorem arc_intersection (h : 3*r < n) {x y : Fin n} (hxy : distance x y ≤ r)
    (z : Fin n) :
    (arc r x z ∧ arc r y z) ↔ distance (retreat y r (by omega)) z ≤ 2*r - distance x y := by
  unfold arc distance retreat
  unfold distance at hxy
  simp only
  grind

theorem closed_count (h : 3*r < n) {x y : Fin n} (hxy : distance x y ≤ r)
    (t : Nat) :
    Size (fun v : Fin n × Fin t => arc r x v.1 ∧ arc r y v.1)
      ((2*r - distance x y + 1)*t) :=
  (arc_count (retreat y r (by omega)) (r := 2*r - distance x y) (by omega) t).congr
    (fun v => (arc_intersection h hxy v.1).symm)

theorem cyclic_edge (h : 3*r < n) {x y : Fin n × Fin t}
    (hxy : x ≠ y) (d : distance x.1 y.1 ≤ r) :
    EdgeF (cyclic r) x y
      (forman ((2*r+1)*t - 1) ((2*r - distance x.1 y.1 + 1)*t - 2)) ∧
    EdgeF (cyclic r) y x
      (forman ((2*r+1)*t - 1) ((2*r - distance x.1 y.1 + 1)*t - 2)) := by
  have degree (u : Fin n × Fin t) : Size (cyclic r u) ((2*r+1)*t - 1) := by
    have e : distance u.1 u.1 ≤ r := by rw [distance_zero]; omega
    have card := closed_count h e t
    rw [distance_zero, Nat.sub_zero] at card
    exact (card.remove (x := u) ⟨Or.inl e, Or.inl e⟩).congr
      (fun v => by simp [cyclic, ne_comm])
  have cx : arc r x.1 x.1 := Or.inl (by rw [distance_zero]; omega)
  have cy : arc r y.1 y.1 := Or.inl (by rw [distance_zero]; omega)
  have both := ((closed_count h d t).remove (x := x) ⟨cx, Or.inr d⟩).remove
    (x := y) ⟨Ne.symm hxy, Or.inl d, cy⟩
  constructor
  · exact ⟨_, _, degree x, both.congr (fun v => by
      simp only [cyclic, ne_comm]; grind), rfl⟩
  · exact ⟨_, _, degree y, both.congr (fun v => by
      simp only [cyclic, ne_comm]; grind), rfl⟩

theorem blowup_edge {x y : Fin n × Fin t} (h : 4 ≤ n) (he : cyclic 1 x y) :
    EdgeF (cyclic 1) x y (if x.1 = y.1 then 3 * (t : Int) else 0) := by
  have ht : 0 < t := Nat.zero_lt_of_lt x.2.isLt
  have calcF {a b : Fin n} (hd : distance a b ≤ 1) :
      forman ((2*1+1)*t - 1) ((2*1 - distance a b + 1)*t - 2) =
        if a = b then 3 * (t : Int) else 0 := by
    unfold forman
    split
    · next e => rw [e, distance_zero]; omega
    · have hne : distance a b = 1 := by unfold distance at hd ⊢; grind
      rw [hne]
      omega
  rcases he.2 with d | d
  · rw [← calcF d]
    exact (cyclic_edge (by omega) he.1 d).1
  · have ee := (cyclic_edge (by omega) (Ne.symm he.1) d).2
    simpa only [calcF d, eq_comm (a := y.1)] using ee

theorem blowup_min (h : 4 ≤ n) (ht : 0 < t) :
    Minimum (cyclic (n := n) (t := t) 1) 0 := by
  constructor
  · intro x y e
    exact ⟨_, blowup_edge h e, by split <;> omega⟩
  · let x : Fin n × Fin t := (⟨0, by omega⟩, ⟨0, ht⟩)
    let y : Fin n × Fin t := (⟨1, by omega⟩, ⟨0, ht⟩)
    have e : cyclic 1 x y := ⟨by simp [x,y], Or.inl (by simp [x,y,distance])⟩
    exact ⟨x, y, e, by simpa [x,y] using blowup_edge h e⟩

theorem square_edge {x y : Fin n × Fin 1} (h : 7 ≤ n) (he : cyclic 2 x y) :
    EdgeF (cyclic 2) x y (if arc 1 x.1 y.1 then 2 else -1) := by
  have hne : x.1 ≠ y.1 := fun e => he.1 (Prod.ext e (by omega))
  have calcF {a b : Fin n} (hn : a ≠ b) (hd : distance a b ≤ 2) :
      forman ((2*2+1)*1 - 1) ((2*2 - distance a b + 1)*1 - 2) =
        if arc 1 a b then 2 else -1 := by
    unfold forman arc distance
    unfold distance at hd
    grind
  rcases he.2 with d | d
  · rw [← calcF hne d]
    exact (cyclic_edge (by omega) he.1 d).1
  · have hsym : arc 1 x.1 y.1 = arc 1 y.1 x.1 := propext or_comm
    have ee := (cyclic_edge (by omega) (Ne.symm he.1) d).2
    simpa only [calcF (Ne.symm hne) d, hsym] using ee

theorem square_min (h : 7 ≤ n) : Minimum (cyclic (n := n) (t := 1) 2) (-1) := by
  constructor
  · intro x y e
    exact ⟨_, square_edge h e, by split <;> omega⟩
  · let x : Fin n × Fin 1 := (⟨0, by omega⟩, 0)
    let y : Fin n × Fin 1 := (⟨2, by omega⟩, 0)
    have e : cyclic 2 x y := ⟨by simp [x,y], Or.inl (by simp [x,y,distance])⟩
    have en : ¬ arc 1 x.1 y.1 := by simp [arc, distance, x, y]; omega
    exact ⟨x, y, e, by simpa [en] using square_edge h e⟩

def number (l : List V) (P : V → Prop) [DecidablePred P] : Nat :=
  (l.filter fun v => decide (P v)).length

theorem size_number {l : List V} (hd : l.Nodup) (hc : ∀ v, v ∈ l)
    (P : V → Prop) [DecidablePred P] : Size P (number l P) := by
  refine ⟨_, List.Pairwise.filter (fun v => decide (P v)) hd, rfl, ?_⟩
  intro v
  simp [hc]

abbrev Rook := Fin 3 × Fin 3

abbrev rook (x y : Rook) : Prop := x ≠ y ∧ (x.1 = y.1 ∨ x.2 = y.2)

def board := fibres (List.finRange 3) 3

theorem rook_edge {x y : Rook} (h : rook x y) : EdgeF rook x y (-1) := by
  have count : ∀ a b c d : Fin 3, rook (a,b) (c,d) →
      number board (rook (a,b)) = 4 ∧
      number board (fun z => rook (a,b) z ∧ rook (c,d) z) = 1 := by decide
  obtain ⟨d, e⟩ := count x.1 x.2 y.1 y.2 h
  have hd : board.Nodup := (fibres_count _ 3 (List.nodup_finRange 3)).1
  have hc : ∀ z : Rook, z ∈ board := fun z => (fibres_mem z).mpr (List.mem_finRange z.1)
  exact ⟨_, _, size_number hd hc _, size_number hd hc _, by rw [d,e]; decide⟩

theorem rook_min : Minimum rook (-1) :=
  ⟨fun _ _ e => ⟨_, rook_edge e, Int.le_refl _⟩,
   (0,0), (0,1), by decide, rook_edge (by decide)⟩

/- The bits of x encode its three coordinates. -/
abbrev cube (x y : Fin 8) : Prop :=
  (x.val ^^^ y.val) = 1 ∨ (x.val ^^^ y.val) = 2 ∨ (x.val ^^^ y.val) = 4

theorem cube_edge {x y : Fin 8} (h : cube x y) : EdgeF cube x y (-2) := by
  have count : ∀ a b : Fin 8, cube a b →
      number (List.finRange 8) (cube a) = 3 ∧
      number (List.finRange 8) (fun z => cube a z ∧ cube b z) = 0 := by decide
  obtain ⟨d, e⟩ := count x y h
  exact ⟨_, _, size_number (List.nodup_finRange 8) List.mem_finRange _,
    size_number (List.nodup_finRange 8) List.mem_finRange _, by rw [d,e]; decide⟩

theorem cube_min : Minimum cube (-2) :=
  ⟨fun _ _ e => ⟨_, cube_edge e, Int.le_refl _⟩,
   0, 1, by decide, cube_edge (by decide)⟩

/- A closed edge relation allows repeated vertices. The triangle law then
   includes both antisymmetry and vanishing on the diagonal. -/
def Cocycles (R : V → V → Prop) (c : V → V → Int) : Prop :=
  ∀ x y z, R x y → R y z → R x z → c x z = c x y + c y z

def Extends (E R : V → V → Prop) : Prop := ∀ x y, R x y ↔ x = y ∨ E x y

/- Additive representatives for all integral cohomology classes.
   The last condition gives injectivity modulo coboundaries. -/
def BettiOne (E : V → V → Prop) (k : Nat) : Prop :=
  ∃ (R : V → V → Prop) (u : (Fin k → Int) → V → V → Int),
    Extends E R ∧
    (∀ a b x y, u (fun i => a i + b i) x y = u a x y + u b x y) ∧
    (∀ a, Cocycles R (u a)) ∧
    (∀ c, Cocycles R c → ∃ a, ∃ p : V → Int, ∀ x y, R x y → c x y = u a x y + p y - p x) ∧
    ∀ a, ∀ p : V → Int, (∀ x y, R x y → u a x y = p y - p x) → ∀ i, a i = 0

def Connected (E : V → V → Prop) : Prop :=
  ∃ root : V, ∀ P : V → Prop, P root → (∀ x y, E x y → P x → P y) → ∀ x, P x


/- The seven tree edges are followed by the five remaining edges. -/
theorem cube_up {x y : Fin 8} (e : cube x y) (h : x < y) :
    (x = 0 ∧ y = 1) ∨ (x = 0 ∧ y = 2) ∨ (x = 0 ∧ y = 4) ∨
    (x = 1 ∧ y = 3) ∨ (x = 1 ∧ y = 5) ∨ (x = 2 ∧ y = 6) ∨
    (x = 3 ∧ y = 7) ∨ (x = 2 ∧ y = 3) ∨ (x = 4 ∧ y = 5) ∨
    (x = 4 ∧ y = 6) ∨ (x = 5 ∧ y = 7) ∨ (x = 6 ∧ y = 7) := by
  revert x y
  decide

abbrev cubeClosed (x y : Fin 8) := x = y ∨ cube x y

def chord (a : Fin 5 → Int) (x y : Fin 8) : Int :=
  match x.val, y.val with
  | 2, 3 => a 0
  | 4, 5 => a 1
  | 4, 6 => a 2
  | 5, 7 => a 3
  | 6, 7 => a 4
  | _, _ => 0

def cubeClass (a : Fin 5 → Int) (x y : Fin 8) : Int := chord a x y - chord a y x

def treeSum (c : Fin 8 → Fin 8 → Int) (x : Fin 8) : Int :=
  match x.val with
  | 1 => c 0 1
  | 2 => c 0 2
  | 3 => c 0 1 + c 1 3
  | 4 => c 0 4
  | 5 => c 0 1 + c 1 5
  | 6 => c 0 2 + c 2 6
  | 7 => c 0 1 + c 1 3 + c 3 7
  | _ => 0

def chordValues (c : Fin 8 → Fin 8 → Int) (i : Fin 5) : Int :=
  let f (x y : Fin 8) := c x y - treeSum c y + treeSum c x
  match i.val with
  | 0 => f 2 3
  | 1 => f 4 5
  | 2 => f 4 6
  | 3 => f 5 7
  | _ => f 6 7

theorem cube_form (c : Fin 8 → Fin 8 → Int) {x y : Fin 8} (e : cube x y)
    (h : x < y) :
    c x y = cubeClass (chordValues c) x y + treeSum c y - treeSum c x := by
  rcases cube_up e h with
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    simp [cubeClass, chord, chordValues, treeSum,
      show (3 : Fin 8).val = 3 from rfl, show (4 : Fin 8).val = 4 from rfl,
      show (5 : Fin 8).val = 5 from rfl, show (6 : Fin 8).val = 6 from rfl,
      show (7 : Fin 8).val = 7 from rfl, show (3 : Fin 5).val = 3 from rfl,
      show (4 : Fin 5).val = 4 from rfl] <;> omega

theorem cube_independent (a : Fin 5 → Int) (p : Fin 8 → Int)
    (h : ∀ x y, cubeClosed x y → cubeClass a x y = p y - p x) : ∀ i, a i = 0 := by
  have h01 := h 0 1 (by decide)
  have h02 := h 0 2 (by decide)
  have h04 := h 0 4 (by decide)
  have h13 := h 1 3 (by decide)
  have h15 := h 1 5 (by decide)
  have h26 := h 2 6 (by decide)
  have h37 := h 3 7 (by decide)
  have h23 := h 2 3 (by decide)
  have h45 := h 4 5 (by decide)
  have h46 := h 4 6 (by decide)
  have h57 := h 5 7 (by decide)
  have h67 := h 6 7 (by decide)
  intro i
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  clear h
  simp [cubeClass, chord, show (3 : Fin 8).val = 3 from rfl, show (4 : Fin 8).val = 4 from rfl,
    show (5 : Fin 8).val = 5 from rfl, show (6 : Fin 8).val = 6 from rfl,
    show (7 : Fin 8).val = 7 from rfl] at *
  rcases cases with rfl | rfl | rfl | rfl | rfl <;> omega

theorem cube_betti : BettiOne cube 5 := by
  refine ⟨cubeClosed, cubeClass, fun _ _ => Iff.rfl, ?_, ?_, ?_, cube_independent⟩
  · intro a b x y
    have add (v w : Fin 8) : chord (fun i => a i + b i) v w =
        chord a v w + chord b v w := by unfold chord; split <;> rfl
    unfold cubeClass
    rw [add, add]
    omega
  · have noTriangle : ∀ x y z, cubeClosed x y → cubeClosed y z → cubeClosed x z →
        x = y ∨ y = z ∨ x = z := by decide
    intro a x y z e f g
    rcases noTriangle _ _ _ e f g with rfl | rfl | rfl <;> unfold cubeClass <;> omega
  · intro c hc
    refine ⟨chordValues c, treeSum c, ?_⟩
    intro x y e
    have id := hc x x x (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
    rcases e with rfl | e
    · unfold cubeClass
      omega
    by_cases lt : x < y
    · exact cube_form c e lt
    have rev : ∀ x y, cube x y → ¬ x < y → cube y x ∧ y < x := by decide
    obtain ⟨f, gt⟩ := rev x y e lt
    have hh := cube_form c f gt
    have skew := hc x y x (Or.inr e) (Or.inr f) (Or.inl rfl)
    unfold cubeClass at hh ⊢
    omega

theorem cube_connected : Connected cube := by
  refine ⟨0, ?_⟩
  intro P h s x
  have p := s 0 1 (by decide) h
  have q := s 0 2 (by decide) h
  have t := s 1 3 (by decide) p
  have cases : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h
  · exact p
  · exact q
  · exact t
  · exact s 0 4 (by decide) h
  · exact s 1 5 (by decide) p
  · exact s 2 6 (by decide) q
  · exact s 3 7 (by decide) t


abbrev rookClosed (x y : Rook) := x.1 = y.1 ∨ x.2 = y.2

def corner (i : Fin 4) : Rook :=
  (⟨i.val / 2 + 1, by omega⟩, ⟨i.val % 2 + 1, by omega⟩)

def entry (a : Fin 4 → Int) (x : Rook) : Int :=
  if h : x.1 = 0 ∨ x.2 = 0 then 0 else
  a ⟨2*(x.1.val-1) + (x.2.val-1), by omega⟩

theorem entry_corner (a : Fin 4 → Int) (i : Fin 4) : entry a (corner i) = a i := by
  unfold entry corner
  split
  · next hp => simp only [Fin.ext_iff, Fin.val_zero] at hp; omega
  · congr 1
    apply Fin.ext
    simp only
    omega

theorem corner_entry (f : Rook → Int) (h : ∀ x : Rook, x.1 = 0 ∨ x.2 = 0 → f x = 0)
    (x : Rook) : entry (fun i => f (corner i)) x = f x := by
  unfold entry
  split
  · next h0 => exact (h x h0).symm
  · apply congrArg f
    apply Prod.ext <;> apply Fin.ext <;> simp only [corner] <;> omega

/- Compare the two orders of travel from the origin to each square. -/
def rookClass (a : Fin 4 → Int) (x y : Rook) : Int :=
  if x.1 = y.1 then entry a y - entry a x else 0

theorem rook_cocycle (a : Fin 4 → Int) : Cocycles rookClosed (rookClass a) := by
  intro x y z e f g
  unfold rookClosed at e f g
  unfold rookClass
  grind

theorem rook_spans (c : Rook → Rook → Int) (hc : Cocycles rookClosed c) :
    ∃ a, ∃ p : Rook → Int, ∀ x y, rookClosed x y → c x y = rookClass a x y + p y - p x := by
  let p (x : Rook) := c (0,0) (0,x.2) + c (0,x.2) x
  let q (x : Rook) := c (0,0) (x.1,0) + c (x.1,0) x
  have diag (x : Rook) : c x x = 0 := by
    have d := hc x x x (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
    omega
  have zero : ∀ x : Rook, x.1 = 0 ∨ x.2 = 0 → q x - p x = 0 := by
    rintro ⟨i,j⟩ (e | e)
    · change i = 0 at e
      subst i
      simp [p, q, diag]
    · change j = 0 at e
      subst j
      simp [p, q, diag]
  refine ⟨fun i => q (corner i) - p (corner i), p, ?_⟩
  intro x y e
  unfold rookClass
  split
  · next he =>
    rw [corner_entry _ zero, corner_entry _ zero]
    have eq := hc (x.1,0) x y (Or.inl rfl) e (Or.inl he)
    unfold q
    rw [← he]
    omega
  · next he =>
    have hs := e.resolve_left he
    have eq := hc (0,x.2) x y (Or.inr rfl) e (Or.inr hs)
    unfold p
    rw [← hs]
    omega

theorem rook_independent (a : Fin 4 → Int) (p : Rook → Int)
    (h : ∀ x y, rookClosed x y → rookClass a x y = p y - p x) (i : Fin 4) : a i = 0 := by
  have aux (x : Rook) : entry a x = 0 := by
    have e := h (0,0) (x.1,0) (Or.inr rfl)
    have f := h (0,0) (0,x.2) (Or.inl rfl)
    have g := h (x.1,0) x (Or.inl rfl)
    have k := h (0,x.2) x (Or.inr rfl)
    have zh (j : Fin 3) : entry a (j,0) = 0 := by simp [entry]
    have zv (j : Fin 3) : entry a (0,j) = 0 := by simp [entry]
    simp only [rookClass, zh, zv] at e f g k
    grind
  exact (entry_corner a i).symm.trans (aux (corner i))

theorem rook_betti : BettiOne rook 4 := by
  refine ⟨rookClosed, rookClass, ?_, ?_, rook_cocycle, rook_spans, rook_independent⟩
  · intro x y
    unfold rookClosed rook
    grind
  · intro a b x y
    have add (z : Rook) : entry (fun i => a i + b i) z = entry a z + entry b z := by
      unfold entry
      split <;> rfl
    unfold rookClass
    rw [add, add]
    split <;> omega

theorem rook_connected : Connected rook := by
  refine ⟨(0,0), ?_⟩
  intro P h s x
  have step {u v : Rook} (e : rookClosed u v) (hu : P u) : P v := by
    by_cases he : u = v
    · exact he ▸ hu
    · exact s u v ⟨he, e⟩ hu
  exact step (u := (0,x.2)) (Or.inr rfl) (step (u := (0,0)) (Or.inl rfl) h)


/- A representative of the generator counts crossings of the cut
   between n-1 and 0. The bound 3r < n prevents a triangle winding once. -/
abbrev cyclicClosed (r : Nat) (x y : Fin n × Fin t) := arc r x.1 y.1

def winding (r : Nat) (a : Int) (x y : Fin n × Fin t) : Int :=
  if y.1.val + r < x.1.val then a else if x.1.val + r < y.1.val then -a else 0

theorem winding_cocycle (h : 3*r < n) (a : Int) :
    Cocycles (cyclicClosed (n := n) (t := t) r) (winding r a) := by
  intro x y z e f g
  unfold cyclicClosed arc distance at e f g
  unfold winding
  grind

def atIndex (hn : 0 < n) (s : Fin t) (i : Nat) : Fin n × Fin t :=
  (⟨if i < n then i else 0, by split <;> omega⟩, s)

theorem index_val (hn : 0 < n) (s : Fin t) {i : Nat} (hi : i < n) :
    (atIndex hn s i).1.val = i := ite_eq_left hi

theorem direct_arc {x y : Fin n × Fin t} (a : x.1.val ≤ y.1.val)
    (b : y.1.val ≤ x.1.val + r) : cyclicClosed r x y :=
  Or.inl (by unfold distance; rw [ite_eq_left a]; omega)

theorem closed_refl (x : Fin n × Fin t) : cyclicClosed r x x :=
  Or.inl (by rw [distance_zero]; omega)

theorem linear_chain (h : 0 < r) (hn : 0 < n) (s : Fin t)
    (P : Fin n × Fin t → Prop) (p : P (atIndex hn s 0))
    (step : ∀ x y : Fin n × Fin t, x.1.val ≤ y.1.val → y.1.val ≤ x.1.val + r → P x → P y) :
    ∀ x, P x := by
  have spine (i : Nat) (hi : i < n) : P (atIndex hn s i) := by
    induction i with
    | zero => exact p
    | succ i ih =>
      have e := index_val hn s hi
      have f := index_val hn s (i := i) (by omega)
      exact step _ _ (by omega) (by omega) (ih (by omega))
  intro x
  have e := index_val hn s x.1.isLt
  exact step _ _ (by omega) (by omega) (spine x.1.val x.1.isLt)

theorem cyclic_connected (h : 0 < r) (hn : 0 < n) (ht : 0 < t) :
    Connected (cyclic (n := n) (t := t) r) := by
  let s : Fin t := ⟨0,ht⟩
  refine ⟨atIndex hn s 0, ?_⟩
  intro P hp step
  apply linear_chain h hn s P hp
  intro x y a b hx
  by_cases e : x = y
  · exact e ▸ hx
  exact step x y ⟨e, direct_arc a b⟩ hx

def pathSum (c : V → V → Int) (v : Nat → V) : Nat → Int
  | 0 => 0
  | i+1 => pathSum c v i + c (v i) (v (i+1))

theorem path_integral {c : Fin n × Fin t → Fin n × Fin t → Int}
    (hc : Cocycles (cyclicClosed r) c) (hn : 0 < n) (s : Fin t)
    {i j : Nat} (hj : j < n) (a : i ≤ j) (b : j ≤ i+r) :
    pathSum c (atIndex hn s) j =
      pathSum c (atIndex hn s) i + c (atIndex hn s i) (atIndex hn s j) := by
  let v := atIndex hn s
  have diag (x : Fin n × Fin t) : c x x = 0 := by
    have e := hc x x x (closed_refl x) (closed_refl x) (closed_refl x)
    omega
  induction j with
  | zero =>
    have e : i = 0 := by omega
    rw [e, diag, Int.add_zero]
  | succ j ih =>
    by_cases e : i = j+1
    · rw [e, diag, Int.add_zero]
    have hi := index_val hn s (i := i) (by omega)
    have he := index_val hn s (i := j) (by omega)
    have he' := index_val hn s hj
    have tri := hc (v i) (v j) (v (j+1))
      (direct_arc (by unfold v; omega) (by unfold v; omega))
      (direct_arc (by unfold v; omega) (by unfold v; omega))
      (direct_arc (by unfold v; omega) (by unfold v; omega))
    unfold v at tri
    rw [pathSum, ih (by omega) (by omega) (by omega), tri, Int.add_assoc]

def potential (c : Fin n × Fin t → Fin n × Fin t → Int) (hn : 0 < n)
    (s : Fin t) (x : Fin n × Fin t) : Int :=
  pathSum c (atIndex hn s) x.1.val + c (atIndex hn s x.1.val) x

theorem potential_diff {c : Fin n × Fin t → Fin n × Fin t → Int}
    (hc : Cocycles (cyclicClosed r) c) (hn : 0 < n) (s : Fin t)
    {x y : Fin n × Fin t} (a : x.1.val ≤ y.1.val) (b : y.1.val ≤ x.1.val+r) :
    c x y = potential c hn s y - potential c hn s x := by
  have hi := index_val hn s x.1.isLt
  have hj := index_val hn s y.1.isLt
  have e := hc (atIndex hn s x.1.val) x y
    (direct_arc (by omega) (by omega)) (direct_arc a b)
    (direct_arc (by omega) (by omega))
  have f := hc (atIndex hn s x.1.val) (atIndex hn s y.1.val) y
    (direct_arc (by omega) (by omega)) (direct_arc (by omega) (by omega))
    (direct_arc (by omega) (by omega))
  have g := path_integral hc hn s y.1.isLt a b
  unfold potential
  omega

theorem winding_spans (h : 3*r < n) (s : Fin t)
    (c : Fin n × Fin t → Fin n × Fin t → Int) (hc : Cocycles (cyclicClosed r) c) :
    ∃ a : Int, ∃ p : Fin n × Fin t → Int, ∀ x y, cyclicClosed r x y →
      c x y = winding r a x y + p y - p x := by
  have hn : 0 < n := by omega
  let first := atIndex hn s 0
  let last := atIndex hn s (n-1)
  have hf : first.1.val = 0 := index_val hn s hn
  have hl : last.1.val = n-1 := index_val hn s (by omega)
  let p := potential c hn s
  let a := c last first + p last - p first
  have direct {x y : Fin n × Fin t} (e : distance x.1 y.1 ≤ r) :
      c x y = winding r a x y + p y - p x := by
    unfold distance at e
    by_cases le : x.1.val ≤ y.1.val
    · rw [ite_eq_left le] at e
      have pd : c x y = p y - p x := potential_diff hc hn s le (by omega)
      unfold winding
      split <;> try split
      all_goals omega
    · have ne : ¬ x.1.val ≤ y.1.val := le
      rw [ite_eq_right ne] at e
      have ex : cyclicClosed r x last := direct_arc (by omega) (by omega)
      have ey : cyclicClosed r first y := direct_arc (by omega) (by omega)
      have ez : cyclicClosed r last y := Or.inl (by unfold distance; split <;> omega)
      have ew : cyclicClosed r last first := Or.inl (by unfold distance; split <;> omega)
      have eu : cyclicClosed r x y := Or.inl (by unfold distance; rw [ite_eq_right ne]; exact e)
      have px : c x last = p last - p x := potential_diff hc hn s (by omega) (by omega)
      have py : c first y = p y - p first := potential_diff hc hn s (by omega) (by omega)
      rw [hc x last y ex ez eu, hc last first y ew ey ez, px, py]
      unfold winding a
      split <;> omega
  refine ⟨a, p, ?_⟩
  intro x y e
  rcases e with ex | ey
  · exact direct ex
  have fx := hc x x x (closed_refl x) (closed_refl x) (closed_refl x)
  have fy := hc x y x (Or.inr ey) (Or.inl ey) (closed_refl x)
  have pd := direct ey
  unfold winding at pd ⊢
  grind

theorem winding_independent (h : 3*r < n) (hr : 0 < r) (s : Fin t)
    (a : Int) (p : Fin n × Fin t → Int)
    (e : ∀ x y, cyclicClosed r x y → winding r a x y = p y - p x) : a = 0 := by
  have hn : 0 < n := by omega
  let first := atIndex hn s 0
  let last := atIndex hn s (n-1)
  have hf : first.1.val = 0 := index_val hn s hn
  have hl : last.1.val = n-1 := index_val hn s (by omega)
  have const : ∀ x, p x = p first := by
    apply linear_chain hr hn s (fun x => p x = p first) rfl
    intro x y lo hi px
    have eq := e x y (direct_arc lo hi)
    unfold winding at eq
    grind
  have cut := e last first (Or.inl (by unfold distance; split <;> omega))
  rw [const last] at cut
  unfold winding at cut
  split at cut <;> omega

theorem cyclic_betti (h : 3*r < n) (hr : 0 < r) (ht : 0 < t) :
    BettiOne (cyclic (n := n) (t := t) r) 1 := by
  let s : Fin t := ⟨0,ht⟩
  refine ⟨cyclicClosed r, fun a => winding r (a 0), ?_, ?_,
    fun _ => winding_cocycle h _, ?_, ?_⟩
  · intro x y
    constructor
    · intro e
      by_cases eq : x = y
      · exact Or.inl eq
      exact Or.inr ⟨eq,e⟩
    · rintro (rfl | e)
      · exact closed_refl x
      exact e.2
  · intro a b x y
    simp only [winding]
    split <;> try split
    all_goals omega
  · intro c hc
    obtain ⟨a, p, hp⟩ := winding_spans h s c hc
    exact ⟨fun _ => a, p, hp⟩
  · intro a p hp i
    have hi : i = 0 := by omega
    rw [hi]
    exact winding_independent h hr s (a 0) p hp

theorem blowup_converse (h : 4 ≤ n) (ht : 0 < t) :
    let E := cyclic (n := n) (t := t) 1
    Connected E ∧ Minimum E 0 ∧ BettiOne E 1 :=
  ⟨cyclic_connected (by decide) (by omega) ht, blowup_min h ht,
    cyclic_betti (by omega) (by decide) ht⟩

theorem square_converse (h : 7 ≤ n) :
    let E := cyclic (n := n) (t := 1) 2
    Connected E ∧ Minimum E (-1) ∧ BettiOne E 1 :=
  ⟨cyclic_connected (by decide) (by omega) (by decide), square_min h,
    cyclic_betti (by omega) (by decide) (by decide)⟩

theorem rook_converse : Connected rook ∧ Minimum rook (-1) ∧ BettiOne rook 4 :=
  ⟨rook_connected, rook_min, rook_betti⟩

theorem cube_sharpness : Connected cube ∧ Minimum cube (-2) ∧ BettiOne cube 5 :=
  ⟨cube_connected, cube_min, cube_betti⟩

end Sharpness

namespace FCH

variable {G : Type} [Ab G] {K : Type} [Lean.Grind.Field K]

/-- Complex characters separate points of every finite abelian group. -/
def Separates (G K : Type) [Ab G] [Lean.Grind.Field K] :=
  ∀ x : G, x ≠ 0 → ∃ χ : G → K, Character χ ∧ χ x ≠ 1

/-- For each order greater than one, every element has a root other than
one. This holds over the complex numbers, including for roots of unity. -/
def HasRoots (K : Type) [Lean.Grind.Field K] : Prop :=
  ∀ n : Nat, 1 < n → ∀ a : K, ∃ z : K, z ^ n = a ∧ z ≠ 1

namespace Extension

/-- The graph of a character on a subgroup. Finiteness makes the domain
closed under inverses, so uniqueness at zero implies uniqueness everywhere. -/
structure PartialCharacter (R : G → K → Prop) : Prop where
  unit : R 0 1
  mul : ∀ {x y a b}, R x a → R y b → R (x+y) (a*b)
  kernel : ∀ {a}, R 0 a → a = 1

variable {R : G → K → Prop}

def domain (R : G → K → Prop) (x : G) := ∃ a, R x a

theorem subgroup (h : PartialCharacter R) : Subgroup (domain R) := by
  have closed : ∀ {x y}, domain R x → domain R y → domain R (x+y) := by
    rintro _ _ ⟨_,hx⟩ ⟨_,hy⟩
    exact ⟨_,h.mul hx hy⟩
  have zero : domain R 0 := ⟨_,h.unit⟩
  refine ⟨zero,closed,?_⟩
  intro x hx
  have all (n : Nat) : domain R (times x n) := by
    induction n with
    | zero => exact zero
    | succ _ ih => exact closed ih hx
  obtain ⟨n,hn,e⟩ := positive_period x
  cases n with
  | zero => omega
  | succ n =>
    have k := congrArg (· + -x) e
    rw [times_succ,add_assoc,add_neg,add_zero,zero_add] at k
    exact k ▸ all n

theorem unique (h : PartialCharacter R) {x : G} {a b : K} (u : R x a) (v : R x b) :
    a = b := by
  obtain ⟨t,ht⟩ := (subgroup h).neg (show domain R x from ⟨_,u⟩)
  have ha := h.kernel (show R 0 (a*t) by simpa using h.mul u ht)
  have hb := h.kernel (show R 0 (b*t) by simpa using h.mul v ht)
  grind

/-- Adjoin x by taking a root at the first positive multiple in the domain. -/
theorem extend (roots : HasRoots K) (h : PartialCharacter R) {x : G} (out : ¬ domain R x) :
    ∃ S, PartialCharacter S ∧ (∀ y a, R y a → S y a) ∧ ∃ z, S x z ∧ z ≠ 1 := by
  have s := subgroup h
  obtain ⟨n,hn,⟨a,ha⟩,first⟩ := Cyclic.first_return s x
  have gt : 1 < n := by
    by_cases e : n = 1
    · subst n
      exact False.elim (out ⟨a,by simpa [times] using ha⟩)
    omega
  obtain ⟨z,hz,ne⟩ := roots n gt a
  let S (y : G) (b : K) := ∃ i : Nat, ∃ u t, R u t ∧ y = u + times x i ∧ b = t * z^i
  have incl (y b) (hy : R y b) : S y b :=
    ⟨0,y,b,hy,by simp,by rw [Lean.Grind.Semiring.pow_zero, Lean.Grind.Semiring.mul_one]⟩
  refine ⟨S,⟨incl _ _ h.unit,?_,?_⟩,incl,z,?_,ne⟩
  · rintro _ _ _ _ ⟨i,u,b,hb,rfl,rfl⟩ ⟨j,v,c,hc,rfl,rfl⟩
    refine ⟨i+j,u+v,b*c,h.mul hb hc,?_,?_⟩
    · rw [Cyclic.times_plus,exchange u]
    · rw [Lean.Grind.Semiring.pow_add]
      grind
  · rintro _ ⟨i,u,t,ht,e,rfl⟩
    have hi : domain R (times x i) := by
      have k := congrArg (-u + ·) e
      rw [add_zero,neg_add_cancel] at k
      rw [← k]
      exact s.neg ⟨t,ht⟩
    have small : domain R (times x (i%n)) := by
      have sub := Cyclic.symm s (Cyclic.reduce s (show domain R (times x n) from ⟨a,ha⟩) i)
      exact QuotientGrid.inside s (fun _ h => h) hi sub
    have rem : i%n = 0 := by
      by_cases pos : 0 < i%n
      · exact False.elim (first _ pos (Nat.mod_lt _ hn) small)
      omega
    have multiple (k : Nat) : R (times x (n*k)) (z^(n*k)) := by
      induction k with
      | zero => rw [Nat.mul_zero,times_zero,Lean.Grind.Semiring.pow_zero]; exact h.unit
      | succ k ih =>
        rw [Nat.mul_succ,Cyclic.times_plus,Lean.Grind.Semiring.pow_add,hz]
        exact h.mul ih ha
    have m := multiple (i/n)
    rw [Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero rem)] at m
    apply h.kernel
    rw [e]
    exact h.mul ht m
  · exact ⟨1,0,1,h.unit,by simp [times],by rw [Lean.Grind.Semiring.pow_one,
        Lean.Grind.Semiring.one_mul]⟩

theorem separates (roots : HasRoots K) : Separates G K := by
  intro x hx
  let I (u : G) (a : K) := u = 0 ∧ a = 1
  have start : PartialCharacter I := by
    refine ⟨⟨rfl,rfl⟩,?_,fun e => e.2⟩
    rintro _ _ _ _ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩
    exact ⟨zero_add _,Lean.Grind.Semiring.one_mul _⟩
  obtain ⟨R,h,_,z,hz,ne⟩ := extend roots start (x := x) (fun e => hx e.choose_spec.1)
  have grow (l : List G) : ∃ S, PartialCharacter S ∧ S x z ∧ ∀ y, y ∈ l → domain S y := by
    induction l with
    | nil => exact ⟨R,h,hz,by simp⟩
    | cons y l ih =>
      obtain ⟨S,s,sz,all⟩ := ih
      by_cases hy : domain S y
      · exact ⟨S,s,sz,fun u hu => (List.mem_cons.mp hu).elim (fun e => e.symm ▸ hy) (all u)⟩
      obtain ⟨T,t,inc,b,hb,_⟩ := extend roots s hy
      refine ⟨T,t,inc _ _ sz,?_⟩
      intro u hu
      rcases List.mem_cons.mp hu with rfl | inl
      · exact ⟨b,hb⟩
      obtain ⟨a,ha⟩ := all _ inl
      exact ⟨a,inc _ _ ha⟩
  obtain ⟨S,s,sz,all⟩ := grow Ab.elems
  let χ (u : G) := (all u (Ab.complete u)).choose
  have mem (u : G) : S u (χ u) := (all u (Ab.complete u)).choose_spec
  have d : χ x ≠ 1 := by rw [unique s (mem x) sz]; exact ne
  exact ⟨χ,⟨s.kernel (mem 0),fun u v => unique s (mem _) (s.mul (mem u) (mem v)),⟨x,d⟩⟩,d⟩

end Extension

namespace Fourier

attribute [local instance] Lean.Grind.Ring.intCast

def Multiplicative (χ : G → K) : Prop := χ 0 = 1 ∧ ∀ x y, χ (x+y) = χ x * χ y

/-- Multiply by a character minus its value at x to remove one nonzero
argument at a time while keeping a nonzero value at the identity. -/
theorem isolate (sep : Separates G K) (P : (G → K) → Prop)
    (base : ∀ χ, Multiplicative χ → P χ)
    (sub : ∀ f g a, P f → P g → P (fun x => f x - a * g x)) :
    ∃ w, P w ∧ w 0 ≠ 0 ∧ ∀ x, x ≠ 0 → w x = 0 := by
  have aux (l : List G) : ∃ w : G → K, w 0 ≠ 0 ∧
      (∀ x, x ∈ l → x ≠ 0 → w x = 0) ∧
      ∀ ψ, Multiplicative ψ → P (fun u => w u * ψ u) := by
    induction l with
    | nil =>
      refine ⟨fun _ => 1, by grind, by simp, ?_⟩
      intro ψ h
      simpa only [Lean.Grind.Semiring.one_mul] using base ψ h
    | cons x l ih =>
      obtain ⟨w,ne,zero,hw⟩ := ih
      by_cases e : x = 0
      · exact ⟨w,ne,fun y hy n => zero y ((List.mem_cons.mp hy).resolve_left
          (fun h => n (h.trans e))) n,hw⟩
      obtain ⟨χ,hχ,d⟩ := sep x e
      refine ⟨fun u => (χ u - χ x) * w u, ?_, ?_, ?_⟩
      · simp only [hχ.unit]
        grind
      · intro y hy n
        rcases List.mem_cons.mp hy with rfl | h
        · grind
        · simp only [zero y h n]
          grind
      · intro ψ h
        have prod : Multiplicative (fun u => χ u * ψ u) := by
          constructor
          · simp only [hχ.unit, h.1]
            grind
          · intro a b
            simp only [hχ.mul, h.2]
            grind
        have eq : (fun u => (χ u - χ x) * w u * ψ u) =
            (fun u => w u * (χ u * ψ u) - χ x * (w u * ψ u)) := by
          funext u
          grind
        rw [eq]
        exact sub _ _ (χ x) (hw _ prod) (hw _ h)
  obtain ⟨w,ne,zero,hw⟩ := aux Ab.elems
  refine ⟨w, ?_, ne, fun x => zero x (Ab.complete x)⟩
  simpa only [Lean.Grind.Semiring.mul_one] using
    hw (fun _ => 1) ⟨rfl,fun _ _ => by grind⟩

def project (c : G → G → Int) (χ : G → K) (v x : G) : K :=
  (Ab.elems.map fun u : G => χ (-u) * (Int.cast (c (v+u) (v+u+x)) : K)).sum

variable {c : G → G → Int} {χ : G → K} {A : G → Prop}

theorem translate (f : G → K) (v : G) :
    (Ab.elems.map fun u => f (v+u)).sum = (Ab.elems.map f).sum := by
  have perm : (Ab.elems.map (v + ·)).Perm Ab.elems := by
    apply (List.perm_ext_iff_of_nodup
      (Sharpness.injective_map Ab.nodup (fun _ _ => cancel v)) Ab.nodup).mpr
    intro a
    exact ⟨fun _ => Ab.complete _,fun _ => List.mem_map.mpr
      ⟨-v+a,Ab.complete _,add_neg_cancel v a⟩⟩
  have same {l m : List K} (h : l.Perm m) : l.sum = m.sum := by
    induction h with
    | nil => rfl
    | cons _ _ ih => simp only [List.sum_cons, ih]
    | swap => simp only [List.sum_cons]; grind
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  simpa only [List.map_map, Function.comp_def] using same (perm.map f)

theorem eigen (c : G → G → Int) (h : Multiplicative χ) (v x : G) :
    project c χ v x = χ v * project c χ 0 x := by
  unfold project
  rw [← translate (fun u => χ (-u) * (Int.cast (c (0+u) (0+u+x)) : K)) v]
  generalize Ab.elems (G := G) = l
  induction l with
  | nil => simp only [List.map_nil, List.sum_nil]; grind
  | cons u l ih =>
    simp only [List.map_cons, List.sum_cons, zero_add] at ih ⊢
    rw [neg_sum v u, h.2, Lean.Grind.Semiring.left_distrib, ← ih]
    have e := h.2 v (-v)
    rw [add_neg, h.1] at e
    grind

theorem triangle (hc : Sharpness.Cocycles (fun v w => A (-v+w)) c)
    (h : Multiplicative χ) : Twisted A χ (project c χ 0) := by
  intro x y hx hy hs
  rw [← eigen c h]
  unfold project
  generalize Ab.elems (G := G) = l
  induction l with
  | nil => simp only [List.map_nil, List.sum_nil]; grind
  | cons u l ih =>
    have e := hc u (u+x) (u+(x+y)) (by simpa using hx)
      (by simpa only [← add_assoc u x y, neg_add_cancel] using hy) (by simpa using hs)
    simp only [List.map_cons, List.sum_cons, zero_add] at ih ⊢
    rw [e, Lean.Grind.Ring.intCast_add, add_comm x u, ← add_assoc u x y, ih]
    grind

def HasPotential (A : G → Prop) (c : G → G → Int) (w : G → K) : Prop :=
  ∃ u : G → K, ∀ v x, A x → project c w v x = u (v+x) - u v

theorem combine (f g : G → K) (a : K) (hf : HasPotential A c f) (hg : HasPotential A c g) :
    HasPotential A c (fun x => f x - a * g x) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  refine ⟨fun v => p v - a * q v, ?_⟩
  intro v x hx
  have lin : project c (fun u => f u - a * g u) v x =
      project c f v x - a * project c g v x := by
    unfold project
    generalize Ab.elems (G := G) = l
    induction l with
    | nil => simp only [List.map_nil, List.sum_nil]; grind
    | cons u l ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ih]
      grind
  rw [lin, hp v x hx, hq v x hx]
  grind

theorem single (c : G → G → Int) {w : G → K} (hz : ∀ x, x ≠ 0 → w x = 0) (v x : G) :
    project c w v x = w 0 * (c v (v+x) : K) := by
  have zero (u : G) (h : u ≠ 0) : w (-u) = 0 :=
    hz _ (fun e => h (by simpa using congrArg Neg.neg e))
  have total (l : List G) (hd : l.Nodup) (h : (0 : G) ∈ l) :
      (l.map fun u => w (-u) * (c (v+u) (v+u+x) : K)).sum = w 0 * (c v (v+x) : K) := by
    induction l with
    | nil => simp at h
    | cons u l ih =>
      obtain ⟨ne,nd⟩ := List.nodup_cons.mp hd
      simp only [List.map_cons, List.sum_cons]
      by_cases e : u = 0
      · subst u
        have tail : (l.map fun a => w (-a) * (c (v+a) (v+a+x) : K)).sum = 0 := by
          clear h nd ih hd
          induction l with
          | nil => rfl
          | cons b l k =>
            simp only [List.mem_cons, not_or] at ne
            simp only [List.map_cons, List.sum_cons, zero b (Ne.symm ne.1), k ne.2]
            grind
        rw [tail,neg_zero,add_zero]
        grind
      · rw [zero u e,ih nd ((List.mem_cons.mp h).resolve_left (Ne.symm e))]
        grind
  exact total _ Ab.nodup (Ab.complete _)

/-- A field potential for an integral cocycle can be normalised at zero.
All its differences along paths are then integers. -/
theorem reconstruct [Lean.Grind.IsCharP K 0] (sep : Separates G K) (g : Cayley A)
    (all : ∀ χ : G → K, Multiplicative χ → HasPotential A c χ) :
    ∃ p : G → Int, ∀ v u, A (-v+u) → c v u = p u - p v := by
  obtain ⟨w,⟨p,hp⟩,ne,hz⟩ := isolate sep (HasPotential A c) all combine
  have step (v x : G) (hx : A x) : w 0 * (c v (v+x) : K) = p (v+x) - p v := by
    rw [← single c hz, hp v x hx]
  have lifts : ∀ v, ∃ m : Int, w 0 * (m : K) = p v - p 0 := by
    apply g.gen
    · exact ⟨0, by rw [Lean.Grind.Ring.intCast_zero]; grind⟩
    rintro v x ⟨m,hm⟩ hx
    refine ⟨m + c v (v+x), ?_⟩
    rw [Lean.Grind.Ring.intCast_add, Lean.Grind.Semiring.left_distrib, hm, step v x hx]
    grind
  let t (v : G) := (lifts v).choose
  have ht (v : G) : w 0 * (t v : K) = p v - p 0 := (lifts v).choose_spec
  refine ⟨t, ?_⟩
  intro v u h
  have eq := step v _ h
  rw [add_neg_cancel] at eq
  have same : (c v u : K) = ((t u - t v : Int) : K) := by
    rw [Lean.Grind.Ring.intCast_sub]
    have := ht u
    have := ht v
    grind
  simpa using (Lean.Grind.IsCharP.intCast_ext_iff (α := K) 0).mp same

theorem trivial_sum (c : G → G → Int) (h : ∀ x, χ x = 1) (x : G) :
    project c χ 0 x = ((Ab.elems.map fun u => c u (u+x)).sum : K) := by
  unfold project
  generalize Ab.elems (G := G) = l
  induction l with
  | nil => exact Lean.Grind.Ring.intCast_zero.symm
  | cons u l ih =>
    simp only [List.map_cons, List.sum_cons, zero_add, h, Lean.Grind.Semiring.one_mul] at ih ⊢
    rw [ih, Lean.Grind.Ring.intCast_add]

theorem reduce [Lean.Grind.IsCharP K 0] (sep : Separates G K) (g : Cayley A)
    (hc : Sharpness.Cocycles (fun v w => A (-v+w)) c)
    (ne : ¬ ∃ p : G → Int, ∀ v u, A (-v+u) → c v u = p u - p v) :
    (∃ f, LocalAdd A f ∧ ∃ x, A x ∧ f x ≠ 0) ∨
    (∃ χ f : G → K, Character χ ∧ Twisted A χ f ∧ ¬ Principal A χ f) := by
  apply Classical.byContradiction
  intro none
  apply ne
  apply reconstruct sep g
  intro χ h
  have twist : Twisted A χ (project c χ 0) := triangle hc h
  by_cases act : ∃ x, χ x ≠ 1
  · have pr : Principal A χ (project c χ 0) :=
      Classical.byContradiction fun n => none (.inr ⟨χ,_,⟨h.1,h.2,act⟩,twist,n⟩)
    obtain ⟨a,ha⟩ := pr
    refine ⟨fun v => -χ v * a, ?_⟩
    intro v x hx
    rw [eigen c h, ha x hx]
    simp only [h.2]
    grind
  have one : ∀ x, χ x = 1 := fun x => Classical.byContradiction fun n => act ⟨x,n⟩
  let f (x : G) := (Ab.elems.map fun u => c u (u+x)).sum
  have eq (x : G) : project c χ 0 x = (f x : K) := trivial_sum c one x
  have add : LocalAdd A f := by
    intro x y hx hy hs
    have e := twist hx hy hs
    rw [eq,eq,eq,one,Lean.Grind.Semiring.one_mul,← Lean.Grind.Ring.intCast_add] at e
    simpa using (Lean.Grind.IsCharP.intCast_ext_iff (α := K) 0).mp e
  refine ⟨fun _ => 0, ?_⟩
  intro v x hx
  have zero : f x = 0 := Classical.byContradiction fun n => none (.inl ⟨f,add,x,hx,n⟩)
  rw [eigen c h, eq, zero, Lean.Grind.Ring.intCast_zero]
  grind

end Fourier

/-- A four-cycle also has a two by two grid presentation. Its quotient
group need not be cyclic, even when the quotient graph is a cycle. -/
def CycleBlowup (A : G → Prop) : Prop :=
  ∃ B, 0 < size B ∧ size B = p A ∧
    ((∃ x n, 4 ≤ n ∧ CycleCover A B x 1 n) ∨ (∃ v w, Grid A B 2 v w))

def CycleSquare (A : G → Prop) : Prop :=
  ∃ x n, 7 ≤ n ∧ CycleCover A (fun z => z = 0) x 2 n

def RookGraph (A : G → Prop) : Prop :=
  ∃ B v w, size B = 1 ∧ Grid A B 3 v w

/-- A nonzero integral cohomology class forces one of the three graph
families. The auxiliary field supplies characters that separate points. -/
theorem classification [Lean.Grind.IsCharP K 0] (roots : HasRoots K)
    {A : G → Prop} (g : Cayley A) (bound : ∀ x, steps A x → -1 ≤ curvature A x)
    {c : G → G → Int} (hc : Sharpness.Cocycles (fun v w => A (-v+w)) c)
    (ne : ¬ ∃ p : G → Int, ∀ v u, A (-v+u) → c v u = p u - p v) :
    CycleBlowup A ∨ CycleSquare A ∨ RookGraph A := by
  have b := (curvature_iff g).mp bound
  rcases Fourier.reduce (Extension.separates roots) g hc ne with ⟨f,h,n⟩ | ⟨χ,f,ch,t,n⟩
  · rcases trivial_cycle_cover g b h n with ⟨sz,shape⟩ | shape
    · have pos : 0 < size (Trivial.vanishing A f) := size_pos.mpr ⟨0,g.zero,h.zero g⟩
      exact .inl ⟨_,pos,sz,.inl shape⟩
    exact .inr (.inl shape)
  obtain ⟨_,_,_,a,d,cl⟩ := nontrivial_character g ch t b n
  rcases cl.shape with ⟨sz,v,w,_,_,grid⟩ | ⟨sz,_,v,w,_,_,grid⟩
  · exact .inl ⟨_,size_pos.mpr ⟨0,cl.common.zero⟩,sz,.inr ⟨v,w,grid⟩⟩
  exact .inr (.inr ⟨_,v,w,sz,grid⟩)

end FCH
