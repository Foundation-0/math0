import QldpcKunneth.Algebra

/-!
# Dimension and rank over the field with two elements

Subspaces are predicates. A basis is a list in which no vector is a combination of the later ones.
The rank of a matrix counts the columns that are not combinations of the later columns.
-/

namespace QldpcKunneth

section Span
variable {V W : Type} [AddMon V] [Char2 V] [AddMon W] [Char2 W]

/-- `Span l x` says that `x` is a sum of some of the vectors in `l`. -/
def Span : List V → V → Prop
  | [], x => x = 0
  | b :: l, x => Span l x ∨ Span l (x + b)

/-- No vector of the list is a combination of the later ones. -/
def Indep : List V → Prop
  | [] => True
  | b :: l => ¬Span l b ∧ Indep l

/-- `S` has a basis of `d` vectors. -/
def HasDim (S : V → Prop) (d : Nat) : Prop :=
  ∃ l : List V, l.length = d ∧ Indep l ∧ ∀ x, S x ↔ Span l x

omit [Char2 V] in
theorem span_zero : ∀ l : List V, Span l 0
  | [] => rfl
  | _ :: l => Or.inl (span_zero l)

theorem span_add : ∀ {l : List V} {x y : V}, Span l x → Span l y → Span l (x + y)
  | [], x, y, hx, hy => by rw [show x = 0 from hx, show y = 0 from hy]; exact zero_add 0
  | b :: l, x, y, hx, hy => by
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact Or.inl (span_add hx hy)
    · exact Or.inr (by have := span_add hx hy; rwa [← add_assoc] at this)
    · refine Or.inr ?_
      have := span_add hx hy
      rwa [add_assoc, add_comm b y, ← add_assoc] at this
    · refine Or.inl ?_
      have := span_add hx hy
      rwa [add_swap, add_self, add_zero] at this

theorem span_head (b : V) (l : List V) : Span (b :: l) b :=
  Or.inr (by rw [add_self]; exact span_zero l)

theorem span_of_mem : ∀ {l : List V} {x : V}, x ∈ l → Span l x
  | [], _, h => absurd h List.not_mem_nil
  | b :: l, x, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact span_head _ _
    · exact Or.inl (span_of_mem h)

/-- The span is the least set closed under sums that contains the list. -/
theorem span_least {S : V → Prop} (h0 : S 0) (ha : ∀ x y, S x → S y → S (x + y)) :
    ∀ {l : List V}, (∀ x, x ∈ l → S x) → ∀ x, Span l x → S x
  | [], _, x, hx => by rw [show x = 0 from hx]; exact h0
  | b :: l, h, x, hx => by
    have ih := span_least h0 ha (l := l) fun y hy => h y (List.mem_cons_of_mem _ hy)
    rcases hx with hx | hx
    · exact ih x hx
    · have := ha _ _ (ih _ hx) (h b List.mem_cons_self)
      rwa [add_self_right] at this

theorem span_mono {l m : List V} (h : ∀ x, x ∈ l → Span m x) : ∀ x, Span l x → Span m x :=
  span_least (span_zero m) (fun _ _ => span_add) h

omit [Char2 V] in
theorem span_append_right (l : List V) : ∀ {m : List V} {x : V}, Span l x → Span (m ++ l) x
  | [], _, h => h
  | _ :: _, _, h => Or.inl (span_append_right l h)

theorem span_append_left {m l : List V} {x : V} (h : Span l x) : Span (l ++ m) x :=
  span_mono (fun _ hy => span_of_mem (List.mem_append_left m hy)) x h

theorem span_append : ∀ {l m : List V} {x : V},
    Span (l ++ m) x ↔ ∃ y, Span m y ∧ Span l (x + y)
  | [], m, x => ⟨fun h => ⟨x, h, add_self x⟩, fun ⟨y, hy, h⟩ => eq_of_add_eq_zero h ▸ hy⟩
  | b :: l, m, x => by
    constructor
    · rintro (h | h)
      · obtain ⟨y, hy, h⟩ := span_append.mp h
        exact ⟨y, hy, Or.inl h⟩
      · obtain ⟨y, hy, h⟩ := span_append.mp h
        exact ⟨y, hy, Or.inr (by rwa [add_assoc, add_comm b y, ← add_assoc] at h)⟩
    · rintro ⟨y, hy, h | h⟩
      · exact Or.inl (span_append.mpr ⟨y, hy, h⟩)
      · exact Or.inr (span_append.mpr ⟨y, hy, by rwa [add_assoc, add_comm b y, ← add_assoc]⟩)

/-! ### Exchange -/

/-- A vector of the span of `cs ++ bs` outside the span of `bs` can replace one entry of `cs`. -/
theorem exchange (b : V) (bs : List V) : ∀ cs : List V, Span (cs ++ bs) b → ¬Span bs b →
    ∃ ds : List V, cs.length = ds.length + 1 ∧
      ∀ x, Span (cs ++ bs) x ↔ Span (ds ++ b :: bs) x
  | [], h, hn => absurd h hn
  | c :: cs, h, hn => by
    rcases h with h | h
    · obtain ⟨ds, hl, hs⟩ := exchange b bs cs h hn
      refine ⟨c :: ds, by rw [List.length_cons, List.length_cons, hl], fun x => ?_⟩
      exact or_congr (hs x) (hs (x + c))
    · refine ⟨cs, List.length_cons, fun x => ⟨?_, ?_⟩⟩
      · have hc : Span (cs ++ b :: bs) c := by
          have h1 : Span (cs ++ b :: bs) (b + c) := span_mono (fun y hy => by
            rcases List.mem_append.mp hy with hy | hy
            · exact span_of_mem (List.mem_append_left _ hy)
            · exact span_of_mem (List.mem_append_right _ (List.mem_cons_of_mem _ hy))) _ h
          have h2 : Span (cs ++ b :: bs) b :=
            span_of_mem (List.mem_append_right _ List.mem_cons_self)
          have := span_add h2 h1
          rwa [add_self_left] at this
        refine span_mono (fun y hy => ?_) x
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hc
        · rcases List.mem_append.mp hy with hy | hy
          · exact span_of_mem (List.mem_append_left _ hy)
          · exact span_of_mem (List.mem_append_right _ (List.mem_cons_of_mem _ hy))
      · refine span_mono (fun y hy => ?_) x
        rcases List.mem_append.mp hy with hy | hy
        · exact Or.inl (span_of_mem (List.mem_append_left _ hy))
        · rcases List.mem_cons.mp hy with rfl | hy
          · exact Or.inr h
          · exact Or.inl (span_of_mem (List.mem_append_right _ hy))

/-- An independent list inside a span extends to a spanning list of the original length. -/
theorem steinitz (cs : List V) : ∀ bs : List V, Indep bs → (∀ x, x ∈ bs → Span cs x) →
    ∃ ds : List V, cs.length = ds.length + bs.length ∧ ∀ x, Span cs x ↔ Span (ds ++ bs) x
  | [], _, _ => ⟨cs, rfl, fun x => by rw [List.append_nil]⟩
  | b :: bs, hi, hs => by
    obtain ⟨ds, hl, h⟩ := steinitz cs bs hi.2 fun x hx => hs x (List.mem_cons_of_mem _ hx)
    obtain ⟨es, hl2, h2⟩ := exchange b bs ds ((h b).mp (hs b List.mem_cons_self)) hi.1
    exact ⟨es, by rw [hl, hl2, List.length_cons, Nat.add_right_comm, Nat.add_assoc],
      fun x => (h x).trans (h2 x)⟩

theorem indep_length_le {bs cs : List V} (hi : Indep bs) (hs : ∀ x, x ∈ bs → Span cs x) :
    bs.length ≤ cs.length := by
  obtain ⟨ds, hl, _⟩ := steinitz cs bs hi hs
  rw [hl]; exact Nat.le_add_left _ _

/-- The dimension of a subspace is unique. -/
theorem HasDim.unique {S : V → Prop} {a b : Nat} (ha : HasDim S a) (hb : HasDim S b) : a = b := by
  obtain ⟨l, rfl, hl, hls⟩ := ha
  obtain ⟨m, rfl, hm, hms⟩ := hb
  exact Nat.le_antisymm
    (indep_length_le hl fun x hx => (hms x).mp ((hls x).mpr (span_of_mem hx)))
    (indep_length_le hm fun x hx => (hls x).mp ((hms x).mpr (span_of_mem hx)))

omit [Char2 V] in
theorem HasDim.congr {S T : V → Prop} {d : Nat} (h : HasDim S d) (hst : ∀ x, S x ↔ T x) :
    HasDim T d := by
  obtain ⟨l, hl, hi, hs⟩ := h
  exact ⟨l, hl, hi, fun x => (hst x).symm.trans (hs x)⟩

theorem HasDim.le {S T : V → Prop} {a b : Nat} (hS : HasDim S a) (hT : HasDim T b)
    (h : ∀ x, S x → T x) : a ≤ b := by
  obtain ⟨l, rfl, hl, hls⟩ := hS
  obtain ⟨m, rfl, _, hms⟩ := hT
  exact indep_length_le hl fun x hx => (hms x).mp (h x ((hls x).mpr (span_of_mem hx)))

/-- Spaces of the same dimension, one inside the other, are equal. -/
theorem HasDim.eq_of_le {S T : V → Prop} {d : Nat} (hS : HasDim S d) (hT : HasDim T d)
    (h : ∀ x, S x → T x) : ∀ x, T x → S x := by
  obtain ⟨l, hld, hl, hls⟩ := hS
  obtain ⟨m, hmd, _, hms⟩ := hT
  obtain ⟨ds, hlen, hs⟩ := steinitz m l hl fun x hx => (hms x).mp (h x ((hls x).mpr (span_of_mem hx)))
  have h0 : ds = [] := by
    refine List.length_eq_zero_iff.mp ?_
    rw [hld, hmd] at hlen
    exact (Nat.add_right_cancel (n := 0) (by rw [Nat.zero_add]; exact hlen)).symm
  intro x hx
  have := (hs x).mp ((hms x).mp hx)
  rw [h0] at this
  exact (hls x).mpr this

/-! ### Quotients -/

/-- The quotient of `S` by `T` has dimension `k`: there are `k` elements of `S`, none a combination
of the later ones modulo `T`, and together with `T` they span `S`. -/
def HasQuotDim (S T : V → Prop) (k : Nat) : Prop :=
  ∃ l : List V, l.length = k ∧ (∀ x, S x ↔ ∃ y, T y ∧ Span l (x + y)) ∧
    ∀ m b l', l = m ++ b :: l' → ¬∃ y, T y ∧ Span l' (b + y)

/-- A spanning list as short as the dimension has no redundant entry. -/
theorem not_span_of_length {l : List V} {d : Nat} (h : HasDim (Span l) d) (hl : l.length = d)
    {m l' : List V} {b : V} (he : l = m ++ b :: l') : ¬Span l' b := fun hb => by
  obtain ⟨c, hcd, hc, hcs⟩ := h
  have := indep_length_le (cs := m ++ l') hc fun x hx => span_mono (fun y hy => by
    rw [he] at hy
    rcases List.mem_append.mp hy with hy | hy
    · exact span_of_mem (List.mem_append_left _ hy)
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact span_append_right _ hb
      · exact span_of_mem (List.mem_append_right _ hy)) x ((hcs x).mpr (span_of_mem hx))
  rw [hcd, ← hl, he, List.length_append, List.length_append, List.length_cons] at this
  exact Nat.not_succ_le_self _ this

/-- Dimensions subtract in a quotient. -/
theorem quotDim_of_dims {S T : V → Prop} {s t : Nat} (hS : HasDim S s) (hT : HasDim T t)
    (h : ∀ x, T x → S x) : ∃ k, k + t = s ∧ HasQuotDim S T k := by
  obtain ⟨m, hmd, hm, hms⟩ := id hS
  obtain ⟨l, hld, hl, hls⟩ := hT
  obtain ⟨ds, hlen, hs⟩ := steinitz m l hl fun x hx =>
    (hms x).mp (h x ((hls x).mpr (span_of_mem hx)))
  have hdim : HasDim (Span (ds ++ l)) s := hS.congr fun x => (hms x).trans (hs x)
  have hlen' : (ds ++ l).length = s := by rw [List.length_append, ← hlen, hmd]
  refine ⟨ds.length, by rw [← hld, ← hlen, hmd], ds, rfl, fun x => ?_, ?_⟩
  · rw [hms x, hs x, span_append]
    exact ⟨fun ⟨y, hy, h⟩ => ⟨y, (hls y).mpr hy, h⟩, fun ⟨y, hy, h⟩ => ⟨y, (hls y).mp hy, h⟩⟩
  · rintro n b l' he ⟨y, hy, hb⟩
    refine not_span_of_length hdim hlen' (m := n) (l' := l' ++ l) (b := b) ?_
      (span_append.mpr ⟨y, (hls y).mp hy, hb⟩)
    rw [he, List.append_assoc, List.cons_append]

/-! ### Linear images -/

theorem span_map {f : V → W} (hf : IsAdd f) : ∀ {l : List V} {y : W},
    Span (l.map f) y ↔ ∃ x, Span l x ∧ f x = y
  | [], y => ⟨fun h => ⟨0, rfl, by rw [hf.map_zero]; exact h.symm⟩, fun ⟨x, hx, h⟩ => by
      rw [← h, show x = 0 from hx, hf.map_zero]; rfl⟩
  | b :: l, y => by
    constructor
    · rintro (h | h)
      · obtain ⟨x, hx, h⟩ := (span_map hf).mp h
        exact ⟨x, Or.inl hx, h⟩
      · obtain ⟨x, hx, h⟩ := (span_map hf).mp h
        exact ⟨x + b, Or.inr (by rwa [add_self_right]), by rw [hf.map_add, h, add_self_right]⟩
    · rintro ⟨x, hx | hx, h⟩
      · exact Or.inl ((span_map hf).mpr ⟨x, hx, h⟩)
      · exact Or.inr ((span_map hf).mpr ⟨x + b, hx, by rw [hf.map_add, h]⟩)

/-- An injective linear map preserves dimension. -/
theorem HasDim.map {S : V → Prop} {d : Nat} (h : HasDim S d) {f : V → W} (hf : IsAdd f)
    (hi : ∀ x, S x → f x = 0 → x = 0) : HasDim (fun y => ∃ x, S x ∧ f x = y) d := by
  obtain ⟨l, hl, hin, hs⟩ := h
  refine ⟨l.map f, by rw [List.length_map, hl], ?_, fun y => ?_⟩
  · have key : ∀ m : List V, Indep m → (∀ x, Span m x → S x) → Indep (m.map f) := by
      intro m
      induction m with
      | nil => exact fun _ _ => trivial
      | cons b m ih =>
        refine fun hm hmS => ⟨fun hb => ?_, ih hm.2 fun x hx => hmS x (Or.inl hx)⟩
        obtain ⟨x, hx, he⟩ := (span_map hf).mp hb
        have h0 := hi (x + b) (hmS _ (span_add (Or.inl hx) (span_head b m)))
          (by rw [hf.map_add, he, add_self])
        exact hm.1 (eq_of_add_eq_zero h0 ▸ hx)
    exact key l hin fun x hx => (hs x).mpr hx
  · rw [span_map hf]
    exact ⟨fun ⟨x, hx, h⟩ => ⟨x, (hs x).mp hx, h⟩, fun ⟨x, hx, h⟩ => ⟨x, (hs x).mpr hx, h⟩⟩

/-- Transport along a pair of inverse linear maps between two subspaces. -/
theorem HasDim.equiv {S : V → Prop} {T : W → Prop} {d : Nat} (h : HasDim S d) {f : V → W}
    {g : W → V} (hf : IsAdd f) (hg : IsAdd g) (hST : ∀ x, S x → T (f x) ∧ g (f x) = x)
    (hTS : ∀ y, T y → S (g y) ∧ f (g y) = y) : HasDim T d :=
  (h.map hf fun x hx h0 => by rw [← (hST x hx).2, h0, hg.map_zero]).congr fun y =>
    ⟨fun ⟨x, hx, he⟩ => he ▸ (hST x hx).1, fun hy => ⟨g y, hTS y hy⟩⟩

omit [Char2 V] in
theorem hasDim_zero : HasDim (fun x : V => x = 0) 0 := ⟨[], rfl, trivial, fun _ => Iff.rfl⟩

/-- Dimensions add in a direct product. -/
theorem HasDim.prod {S : V → Prop} {T : W → Prop} {a b : Nat} (hS : HasDim S a)
    (hT : HasDim T b) : HasDim (fun x : V × W => S x.1 ∧ T x.2) (a + b) := by
  obtain ⟨l, hl, hli, hls⟩ := hS
  obtain ⟨m, hm, hmi, hms⟩ := hT
  have h2 : HasDim (fun x : V × W => x.1 = 0 ∧ T x.2) b := by
    refine HasDim.equiv ⟨m, hm, hmi, hms⟩ (f := fun y => ((0 : V), y)) (g := Prod.snd)
      ⟨fun x y => Prod.ext (zero_add 0).symm rfl, rfl⟩ ⟨fun _ _ => rfl, rfl⟩
      (fun x hx => ⟨⟨rfl, hx⟩, rfl⟩) (fun y hy => ⟨hy.2, Prod.ext hy.1.symm rfl⟩)
  obtain ⟨m', hm', hmi', hms'⟩ := h2
  have key : ∀ l : List V, Indep l →
      Indep (l.map (fun v => (v, (0 : W))) ++ m') ∧
      ∀ x : V × W, (Span l x.1 ∧ T x.2) ↔ Span (l.map (fun v => (v, (0 : W))) ++ m') x := by
    intro l
    induction l with
    | nil => exact fun _ => ⟨hmi', hms'⟩
    | cons c l ih =>
      intro hi
      obtain ⟨h1, h2⟩ := ih hi.2
      refine ⟨⟨fun hc => hi.1 ((h2 _).mpr hc).1, h1⟩, fun x => ?_⟩
      refine Iff.trans ?_ (or_congr (h2 x) (h2 (x + (c, 0))))
      show (Span l x.1 ∨ Span l (x.1 + c)) ∧ T x.2 ↔
        (Span l x.1 ∧ T x.2) ∨ (Span l (x.1 + c) ∧ T (x + (c, (0 : W))).2)
      have e : (x + (c, (0 : W))).2 = x.2 := add_zero x.2
      rw [e]
      exact ⟨fun ⟨h, ht⟩ => h.elim (fun h => Or.inl ⟨h, ht⟩) fun h => Or.inr ⟨h, ht⟩,
        fun h => h.elim (fun h => ⟨Or.inl h.1, h.2⟩) fun h => ⟨Or.inr h.1, h.2⟩⟩
  refine ⟨l.map (fun v => (v, (0 : W))) ++ m', by
    rw [List.length_append, List.length_map, hl, hm'], (key l hli).1, fun x => ?_⟩
  exact Iff.trans (and_congr (hls x.1) Iff.rfl) ((key l hli).2 x)

/-! ### Rank and nullity of a list of vectors -/

/-- Membership in a span, decided by trying every combination. -/
def inSpan [DecidableEq V] : List V → V → Bool
  | [], x => decide (x = 0)
  | b :: l, x => inSpan l x || inSpan l (x + b)

omit [Char2 V] in
theorem inSpan_iff [DecidableEq V] : ∀ {l : List V} {x : V}, inSpan l x = true ↔ Span l x
  | [], _ => decide_eq_true_iff
  | b :: l, x => by
    show (inSpan l x || inSpan l (x + b)) = true ↔ _
    rw [Bool.or_eq_true, inSpan_iff, inSpan_iff]; rfl

omit [Char2 V] in
theorem span_dec [DecidableEq V] (l : List V) (x : V) : Span l x ∨ ¬Span l x := by
  cases h : inSpan l x with
  | true => exact Or.inl (inSpan_iff.mp h)
  | false => exact Or.inr fun hs => by rw [inSpan_iff.mpr hs] at h; exact nomatch h

/-- The number of vectors in the list that are not combinations of the later ones. -/
def listRank [DecidableEq V] : List V → Nat
  | [] => 0
  | b :: l => if inSpan l b then listRank l else listRank l + 1

theorem listRank_spec [DecidableEq V] : ∀ l : List V, HasDim (Span l) (listRank l)
  | [] => hasDim_zero
  | b :: l => by
    obtain ⟨m, hm, hi, hs⟩ := listRank_spec l
    rcases span_dec l b with h | h
    · have e : listRank (b :: l) = listRank l := by
        simp only [listRank, inSpan_iff.mpr h, ↓reduceIte]
      rw [e]
      refine HasDim.congr ⟨m, hm, hi, hs⟩ fun x => ⟨Or.inl, fun hx => ?_⟩
      exact span_mono (fun y hy => (List.mem_cons.mp hy).elim (fun e => e ▸ h) span_of_mem) x hx
    · have e : listRank (b :: l) = listRank l + 1 := by
        simp only [listRank, ↓reduceIte, Bool.false_eq_true,
          Bool.eq_false_iff.mpr fun hb => h (inSpan_iff.mp hb)]
      rw [e]
      exact ⟨b :: m, by rw [List.length_cons, hm], ⟨fun hb => h ((hs b).mpr hb), hi⟩,
        fun x => or_congr (hs x) (hs (x + b))⟩

/-- Rank and nullity for a linear map restricted to a span. -/
theorem rank_nullity_list [DecidableEq W] {f : V → W} (hf : IsAdd f) : ∀ l : List V, Indep l →
    ∃ k r, k + r = l.length ∧ HasDim (fun x => Span l x ∧ f x = 0) k ∧
      HasDim (Span (l.map f)) r
  | [], _ => ⟨0, 0, rfl, hasDim_zero.congr fun x => ⟨fun h => ⟨h, by rw [h, hf.map_zero]⟩,
      fun h => h.1⟩, hasDim_zero⟩
  | b :: l, hi => by
    obtain ⟨k, r, hkr, ⟨ks, hk, hki, hks⟩, ⟨rs, hr, hri, hrs⟩⟩ := rank_nullity_list hf l hi.2
    rcases span_dec (l.map f) (f b) with h | h
    · obtain ⟨s, hs, hsb⟩ := (span_map hf).mp h
      refine ⟨k + 1, r, by rw [Nat.add_right_comm, hkr]; rfl,
        ⟨(b + s) :: ks, by rw [List.length_cons, hk], ⟨fun hb => ?_, hki⟩, fun x => ?_⟩, ?_⟩
      · have := span_add ((hks _).mpr hb).1 hs
        rw [add_self_right] at this
        exact hi.1 this
      · have e0 : f (b + s) = 0 := by rw [hf.map_add, hsb, add_self]
        constructor
        · rintro ⟨hx | hx, h0⟩
          · exact Or.inl ((hks x).mp ⟨hx, h0⟩)
          · refine Or.inr ((hks _).mp ⟨?_, by rw [hf.map_add, h0, e0, add_zero]⟩)
            rw [← add_assoc]; exact span_add hx hs
        · rintro (hx | hx)
          · exact ⟨Or.inl ((hks x).mpr hx).1, ((hks x).mpr hx).2⟩
          · have h1 := (hks _).mpr hx
            refine ⟨Or.inr ?_, ?_⟩
            · have := span_add h1.1 hs
              rwa [← add_assoc, add_self_right] at this
            · have := h1.2
              rwa [hf.map_add, e0, add_zero] at this
      · refine HasDim.congr ⟨rs, hr, hri, hrs⟩ fun x => ⟨Or.inl, fun hx => ?_⟩
        exact span_mono (fun y hy => (List.mem_cons.mp hy).elim (fun e => e ▸ h) span_of_mem) x hx
    · refine ⟨k, r + 1, by rw [← Nat.add_assoc, hkr]; rfl,
        HasDim.congr ⟨ks, hk, hki, hks⟩ fun x => ⟨fun hx => ⟨Or.inl hx.1, hx.2⟩, ?_⟩,
        ⟨f b :: rs, by rw [List.length_cons, hr], ⟨fun hb => h ((hrs _).mpr hb), hri⟩,
          fun x => or_congr (hrs x) (hrs (x + f b))⟩⟩
      rintro ⟨hx | hx, h0⟩
      · exact ⟨hx, h0⟩
      · refine absurd ((span_map hf).mpr ⟨x + b, hx, ?_⟩) h
        rw [hf.map_add, h0, zero_add]

end Span

/-! ## Binary matrices -/

section Rank
variable {ι κ : Type}

instance [FinType ι] {V : Type} [DecidableEq V] : DecidableEq (ι → V) := fun f g =>
  if h : (FinType.elems : List ι).all (fun i => decide (f i = g i)) = true then
    isTrue (funext fun i => of_decide_eq_true (List.all_eq_true.mp h i (FinType.complete i)))
  else isFalse fun e => h (List.all_eq_true.mpr fun i _ => decide_eq_true (congrFun e i))

variable [FinType ι] [FinType κ]

/-- The list of columns. -/
def columns (M : Matrix ι κ Bool) : List (ι → Bool) :=
  (FinType.elems : List κ).map fun j i => M i j

/-- The rank of a binary matrix: the number of columns outside the span of the later columns. -/
def rank (M : Matrix ι κ Bool) : Nat := listRank (columns M)

/-- The kernel of a binary matrix. -/
def Ker (M : Matrix ι κ Bool) (x : κ → Bool) : Prop := mulVec M x = 0

/-- The image of a binary matrix. -/
def Im (M : Matrix ι κ Bool) (y : ι → Bool) : Prop := ∃ x, mulVec M x = y

theorem span_listMap {V : Type} [AddMon V] [Char2 V] (s : Bool → V → V)
    (s0 : ∀ v, s false v = 0) (s1 : ∀ v, s true v = v) (f : κ → V) :
    ∀ {l : List κ}, l.Nodup → ∀ y, Span (l.map f) y ↔ ∃ c : κ → Bool,
      listSum (fun j => s (c j) (f j)) l = y
  | [], _, y => ⟨fun h => ⟨fun _ => false, h.symm⟩, fun ⟨_, h⟩ => h.symm⟩
  | j :: l, hn, y => by
    have hn := List.nodup_cons.mp hn
    have key : ∀ (b : Bool) (c : κ → Bool),
        listSum (fun i => s ((fun i => if i = j then b else c i) i) (f i)) (j :: l) =
          s b (f j) + listSum (fun i => s (c i) (f i)) l := by
      intro b c
      rw [listSum]
      refine congr (congrArg _ (by simp only [↓reduceIte])) (listSum_congr fun x hx => ?_)
      have : x ≠ j := fun e => hn.1 (e ▸ hx)
      simp only [eq_false this, ↓reduceIte]
    constructor
    · rintro (h | h)
      · obtain ⟨c, hc⟩ := (span_listMap s s0 s1 f hn.2 y).mp h
        exact ⟨_, (key false c).trans (by rw [s0, zero_add, hc])⟩
      · obtain ⟨c, hc⟩ := (span_listMap s s0 s1 f hn.2 _).mp h
        exact ⟨_, (key true c).trans (by rw [s1, hc, add_comm, add_self_right])⟩
    · rintro ⟨c, hc⟩
      rw [listSum] at hc
      cases hcj : c j with
      | false =>
        rw [hcj, s0, zero_add] at hc
        exact Or.inl ((span_listMap s s0 s1 f hn.2 y).mpr ⟨c, hc⟩)
      | true =>
        rw [hcj, s1] at hc
        refine Or.inr ((span_listMap s s0 s1 f hn.2 _).mpr ⟨c, ?_⟩)
        rw [← hc, add_comm (f j), add_self_right]

omit [FinType ι] in
/-- The span of the columns is the image. -/
theorem span_columns (M : Matrix ι κ Bool) (y : ι → Bool) : Span (columns M) y ↔ Im M y := by
  refine (span_listMap (fun b v i => v i * b) (fun v => funext fun i => mul_zero _)
    (fun v => funext fun i => mul_one _) (fun j i => M i j) FinType.nodup y).trans ?_
  have e : ∀ c : κ → Bool, listSum (fun j i => M i j * c j) (FinType.elems : List κ) = mulVec M c :=
    fun c => funext fun i => sum_apply (fun j i => M i j * c j) i
  exact ⟨fun ⟨c, h⟩ => ⟨c, (e c).symm.trans h⟩, fun ⟨c, h⟩ => ⟨c, (e c).trans h⟩⟩

/-- The rank is the dimension of the image. -/
theorem rank_spec (M : Matrix ι κ Bool) : HasDim (Im M) (rank M) :=
  (listRank_spec (columns M)).congr (span_columns M)

theorem rank_eq_of_im {M : Matrix ι κ Bool} {d : Nat} (h : HasDim (Im M) d) : rank M = d :=
  (rank_spec M).unique h

/-! ### The whole space -/

/-- The unit vector at `j`. -/
def unit (j : κ) : κ → Bool := fun i => delta i j

omit [FinType ι] in
theorem mulVec_unit (M : Matrix ι κ Bool) (j : κ) : mulVec M (unit j) = fun i => M i j :=
  funext fun i => sum_mul_delta j (M i)

theorem indep_units : ∀ {l : List κ}, l.Nodup → Indep (l.map unit)
  | [], _ => trivial
  | j :: l, h => by
    have h := List.nodup_cons.mp h
    refine ⟨fun hs => ?_, indep_units h.2⟩
    have : (unit j : κ → Bool) j = 0 := by
      refine span_least (S := fun x : κ → Bool => x j = 0) rfl
        (fun x y hx hy => by rw [pi_add, hx, hy, zero_add]) (fun x hx => ?_) _ hs
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      exact delta_ne fun e => h.1 (e ▸ hi)
    rw [unit, delta_self] at this
    exact nomatch this

/-- The space of all binary vectors has the expected dimension. -/
theorem hasDim_univ : HasDim (fun _ : κ → Bool => True) (card κ) := by
  refine ⟨(FinType.elems : List κ).map unit, List.length_map _, indep_units FinType.nodup,
    fun x => ⟨fun _ => ?_, fun _ => trivial⟩⟩
  have h := (span_columns (fun i j : κ => (delta i j : Bool)) x).mpr
    ⟨x, funext fun i => sum_delta_mul i x⟩
  exact h

/-- Rank and nullity. -/
theorem rank_nullity (M : Matrix ι κ Bool) : ∃ k, HasDim (Ker M) k ∧ k + rank M = card κ := by
  obtain ⟨l, hl, hi, hs⟩ := hasDim_univ (κ := κ)
  obtain ⟨k, r, hkr, hk, hr⟩ := rank_nullity_list (mulVec_isAdd M) l hi
  refine ⟨k, hk.congr fun x => ⟨fun h => h.2, fun h => ⟨(hs x).mp trivial, h⟩⟩, ?_⟩
  rw [rank_eq_of_im (hr.congr fun y => ?_), hkr, hl]
  rw [span_map (mulVec_isAdd M)]
  exact ⟨fun ⟨x, _, h⟩ => ⟨x, h⟩, fun ⟨x, h⟩ => ⟨x, (hs x).mp trivial, h⟩⟩

theorem rank_add_of_ker {M : Matrix ι κ Bool} {k : Nat} (h : HasDim (Ker M) k) :
    k + rank M = card κ := by
  obtain ⟨k', hk', e⟩ := rank_nullity M
  rwa [h.unique hk']

theorem ker_of_rank (M : Matrix ι κ Bool) {k : Nat} (h : k + rank M = card κ) :
    HasDim (Ker M) k := by
  obtain ⟨k', hk', e⟩ := rank_nullity M
  rwa [Nat.add_right_cancel (h.trans e.symm)]

/-! ### Row rank equals column rank -/

omit [FinType κ] in
/-- If every column lies in the span of `l`, some list of the same length spans every row. -/
theorem rows_of_columns : ∀ (l : List (ι → Bool)) (M : Matrix ι κ Bool),
    (∀ j, Span l fun i => M i j) →
    ∃ m : List (κ → Bool), m.length = l.length ∧ ∀ i, Span m (M i)
  | [], M, h => ⟨[], rfl, fun i => funext fun j => congrFun (h j) i⟩
  | c :: l, M, h => by
    let t : κ → Bool := fun j => !inSpan l fun i => M i j
    obtain ⟨m, hm, hs⟩ := rows_of_columns l (fun i j => M i j + t j * c i) fun j => by
      cases ht : inSpan l fun i => M i j with
      | true =>
        have e : (fun i => M i j + t j * c i) = fun i => M i j := funext fun i => by
          show _ + (!_) * _ = _
          rw [ht]; exact (congrArg _ (zero_mul _)).trans (add_zero _)
        rw [e]; exact inSpan_iff.mp ht
      | false =>
        have e : (fun i => M i j + t j * c i) = (fun i => M i j) + c := funext fun i => by
          show _ + (!_) * _ = _
          rw [ht]; exact congrArg _ (one_mul _)
        rw [e]
        refine (h j).resolve_left fun hs => ?_
        rw [inSpan_iff.mpr hs] at ht; exact nomatch ht
    refine ⟨t :: m, by rw [List.length_cons, List.length_cons, hm], fun i => ?_⟩
    cases hc : c i with
    | false =>
      refine Or.inl ?_
      have e : (fun j => M i j + t j * c i) = M i := funext fun j => by
        rw [hc]; exact (congrArg _ (mul_zero _)).trans (add_zero _)
      rw [← e]; exact hs i
    | true =>
      refine Or.inr ?_
      have e : (fun j => M i j + t j * c i) = M i + t := funext fun j => by
        rw [hc]; exact congrArg _ (mul_one _)
      rw [← e]; exact hs i

theorem rank_transpose_le (M : Matrix ι κ Bool) : rank (transpose M) ≤ rank M := by
  obtain ⟨l, hl, _, hs⟩ := rank_spec M
  obtain ⟨m, hm, hms⟩ := rows_of_columns l M fun j => (hs _).mp ⟨unit j, mulVec_unit M j⟩
  obtain ⟨l', hl', hi', hs'⟩ := rank_spec (transpose M)
  rw [← hl', ← hl, ← hm]
  refine indep_length_le hi' fun x hx => ?_
  have h := (span_columns (transpose M) x).mpr ((hs' x).mpr (span_of_mem hx))
  refine span_mono (fun y hy => ?_) x h
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy
  exact hms i

/-- Row rank equals column rank. -/
theorem rank_transpose (M : Matrix ι κ Bool) : rank (transpose M) = rank M :=
  Nat.le_antisymm (rank_transpose_le M) (rank_transpose_le (transpose M))

end Rank

end QldpcKunneth
