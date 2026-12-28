import OreStrong.Adjacency

/-!
# Strong colourings pull back along covering maps

A covering map `f : G → H` is a graph homomorphism that maps the neighbours of each vertex `v`
of `G` one-to-one onto the neighbours of `f v`.  It preserves degrees, and a strong colouring `g`
of `H` gives the strong colouring `(u, v) ↦ g (f u) (f v)` of `G` with the same colours.
-/

namespace OreStrong

/-- `f` is a covering map from `G` to `H`: a homomorphism that is a bijection from the
neighbours of `v` to the neighbours of `f v`, for every vertex `v` of `G`. -/
structure IsCover (G H : List Edge) (f : Nat → Nat) : Prop where
  hom : ∀ u v, Adj G u v → Adj H (f u) (f v)
  inj : ∀ v u u', Adj G v u → Adj G v u' → f u = f u' → u = u'
  surj : ∀ v, IsVertex G v → ∀ y, Adj H (f v) y → ∃ u, Adj G v u ∧ f u = y

/-- `f` maps the edges of `G` onto the edges of `H`. -/
def EdgeSurj (G H : List Edge) (f : Nat → Nat) : Prop :=
  ∀ s t, Adj H s t → ∃ u v, Adj G u v ∧ f u = s ∧ f v = t

/-! ## Degrees -/

/-- A covering map preserves degrees. -/
theorem IsCover.deg_eq {G H : List Edge} {f : Nat → Nat} (hf : IsCover G H f)
    (hG : simpleB G = true) (hH : simpleB H = true) {v : Nat} (hv : IsVertex G v) :
    deg G v = deg H (f v) := by
  have hG := (simpleB_iff G).mp hG
  have hH := (simpleB_iff H).mp hH
  have key : deg H (f v) = ((nbrs G v).map f).length := by
    apply deg_eq_of_list hH
    · rw [List.pairwise_map]
      refine List.Pairwise.imp_of_mem ?_ (nodup_nbrs hG v)
      intro a b ha hb hab he
      exact hab (hf.inj v a b (mem_nbrs.mp ha) (mem_nbrs.mp hb) he)
    · intro y
      rw [List.mem_map]
      constructor
      · intro hy
        obtain ⟨u, hu, rfl⟩ := hf.surj v hv y hy
        exact ⟨u, mem_nbrs.mpr hu, rfl⟩
      · rintro ⟨u, hu, rfl⟩
        exact hf.hom _ _ (mem_nbrs.mp hu)
  rw [key, List.length_map, deg_eq_nbrs]

/-- A cover has at most the Ore-degree of its base. -/
theorem IsCover.ore_le {G H : List Edge} {f : Nat → Nat} (hf : IsCover G H f)
    (hG : simpleB G = true) (hH : simpleB H = true) : ore G ≤ ore H := by
  apply OreStrong.ore_le
  intro u v huv
  rw [hf.deg_eq hG hH ⟨v, huv⟩, hf.deg_eq hG hH ⟨u, huv.symm⟩]
  exact le_ore (hf.hom u v huv)

/-- A cover that reaches every edge of its base has the same Ore-degree. -/
theorem IsCover.ore_eq {G H : List Edge} {f : Nat → Nat} (hf : IsCover G H f)
    (hG : simpleB G = true) (hH : simpleB H = true) (hs : EdgeSurj G H f) : ore G = ore H := by
  apply Nat.le_antisymm (hf.ore_le hG hH)
  apply OreStrong.ore_le
  intro s t hst
  obtain ⟨u, v, huv, rfl, rfl⟩ := hs s t hst
  rw [← hf.deg_eq hG hH ⟨v, huv⟩, ← hf.deg_eq hG hH ⟨u, huv.symm⟩]
  exact le_ore huv

/-- A nonempty cover of a connected graph reaches every edge. -/
theorem IsCover.edgeSurj_of_connected {G H : List Edge} {f : Nat → Nat} (hf : IsCover G H f)
    (hH : Connected H) (hG : ∃ u v, Adj G u v) : EdgeSurj G H f := by
  intro s t hst
  obtain ⟨u, v, huv⟩ := hG
  have key : ∀ s, Reach H (f u) s → ∃ x, IsVertex G x ∧ f x = s := by
    intro s h
    induction h with
    | refl => exact ⟨u, ⟨v, huv⟩, rfl⟩
    | step _ ha ih =>
      obtain ⟨x, hx, rfl⟩ := ih
      obtain ⟨y, hy, rfl⟩ := hf.surj x hx _ ha
      exact ⟨y, ⟨x, hy.symm⟩, rfl⟩
  obtain ⟨x, hx, rfl⟩ := key s (hH _ _ ⟨_, hf.hom u v huv⟩ ⟨t, hst⟩)
  obtain ⟨y, hy, rfl⟩ := hf.surj x hx t hst
  exact ⟨x, y, hy, rfl, rfl⟩

/-! ## Colourings -/

/-- If `v = x` or `vx` is an edge, then edges `vu` and `xy` with the same image are equal. -/
private theorem same_of_image {G H : List Edge} {f : Nat → Nat} (hf : IsCover G H f)
    (hH : ∀ s, ¬ Adj H s s) {u v x y : Nat} (h1 : Adj G v u) (h2 : Adj G x y)
    (hj : v = x ∨ Adj G v x) (hs : Same (f v, f u) (f x, f y)) : Same (v, u) (x, y) := by
  rcases hj with rfl | hj
  · have : f u = f y := by
      rcases hs with ⟨_, h⟩ | ⟨h, h'⟩
      · exact h
      · exact h'.trans h
    exact Or.inl ⟨rfl, hf.inj v u y h1 h2 this⟩
  · rcases hs with ⟨h, _⟩ | ⟨h, h'⟩
    · have hl := hf.hom v x hj
      simp only at h
      rw [h] at hl
      exact absurd hl (hH _)
    · exact Or.inr ⟨hf.inj x v y hj.symm h2 h, hf.inj v u x h1 hj h'⟩

/-- Distinct conflicting edges of a cover have distinct images. -/
theorem IsCover.image_ne {G H : List Edge} {f : Nat → Nat} (hf : IsCover G H f)
    (hH : ∀ s, ¬ Adj H s s) {u v x y : Nat} (h1 : Adj G u v) (h2 : Adj G x y)
    (hne : ¬ Same (u, v) (x, y)) (hc : Conf G u v x y) :
    ¬ Same (f u, f v) (f x, f y) := by
  intro hs
  apply hne
  obtain ⟨s, t, rfl | rfl, rfl | rfl, hj⟩ := hc
  · exact same_of_image hf hH h1 h2 hj hs
  · exact (same_of_image hf hH h1 h2.symm hj hs.swapR).swapR
  · exact (same_of_image hf hH h1.symm h2 hj hs.swapL).swapL
  · exact (same_of_image hf hH h1.symm h2.symm hj hs.swapL.swapR).swapL.swapR

/-- **Pullback theorem.**  If `f : G → H` is a covering map and `g` is a strong edge colouring
of the simple graph `H` with `k` colours, then `(u, v) ↦ g (f u) (f v)` is a strong edge
colouring of `G` with `k` colours. -/
theorem strong_coloring_pullback {G H : List Edge} {f : Nat → Nat} (hf : IsCover G H f)
    (hH : simpleB H = true) {k : Nat} {g : Nat → Nat → Nat} (hg : IsStrongFn H k g) :
    IsStrongFn G k (fun u v => g (f u) (f v)) := by
  refine ⟨fun u v h => hg.comm _ _ (hf.hom u v h), fun u v h => hg.lt _ _ (hf.hom u v h), ?_⟩
  intro u v x y h1 h2 hne hc
  apply hg.ne _ _ _ _ (hf.hom u v h1) (hf.hom x y h2)
    (hf.image_ne ((simpleB_iff H).mp hH).no_loop h1 h2 hne hc)
  obtain ⟨s, t, hs, ht, hj⟩ := hc
  exact ⟨f s, f t, hs.imp (congrArg f) (congrArg f), ht.imp (congrArg f) (congrArg f),
    hj.imp (congrArg f) (hf.hom s t)⟩

/-- `χ'_s(G) ≤ χ'_s(H)` for every cover `G` of `H`. -/
theorem IsCover.strongColorable {G H : List Edge} {f : Nat → Nat} (hf : IsCover G H f)
    (hG : simpleB G = true) (hH : simpleB H = true) {k : Nat} (h : StrongColorable H k) :
    StrongColorable G k := by
  obtain ⟨g, hg⟩ := (strongColorable_iff_fn hH k).mp h
  exact (strongColorable_iff_fn hG k).mpr ⟨_, strong_coloring_pullback hf hH hg⟩

/-- A cover of a bipartite graph is bipartite. -/
theorem IsCover.bipartite {G H : List Edge} {f : Nat → Nat} (hf : IsCover G H f)
    {side : Nat → Bool} (h : bipartiteB H side = true) :
    bipartiteB G (fun v => side (f v)) = true := by
  unfold bipartiteB at h ⊢
  rw [List.all_eq_true] at h ⊢
  intro e he
  have hs : ∀ s t, Adj H s t → side s ≠ side t := by
    rintro s t (h1 | h1)
    · have := h _ h1
      rw [Bool.not_eq_true', decide_eq_false_iff_not] at this
      exact this
    · have := h _ h1
      rw [Bool.not_eq_true', decide_eq_false_iff_not] at this
      exact fun h' => this h'.symm
  rw [Bool.not_eq_true', decide_eq_false_iff_not]
  exact hs _ _ (hf.hom _ _ (adj_of_mem he))

/-! ## The Ore-degree bound -/

/-- The bound of Conjecture 1.1 for the graph `E`: `χ'_s(E) ≤ ⌊θ(E)²/4⌋`. -/
def OreBound (E : List Edge) : Prop := StrongColorable E (ore E * ore E / 4)

/-- Every cover of a graph with the Ore-degree bound can be coloured with `⌊θ(H)²/4⌋` colours,
where `θ(H)` is the Ore-degree of the base. -/
theorem IsCover.colorable_base {G H : List Edge} {f : Nat → Nat} (hf : IsCover G H f)
    (hG : simpleB G = true) (hH : simpleB H = true) (h : OreBound H) :
    StrongColorable G (ore H * ore H / 4) := hf.strongColorable hG hH h

/-- The Ore-degree bound passes to every cover that reaches all edges of its base. -/
theorem IsCover.oreBound {G H : List Edge} {f : Nat → Nat} (hf : IsCover G H f)
    (hG : simpleB G = true) (hH : simpleB H = true) (hs : EdgeSurj G H f) (h : OreBound H) :
    OreBound G := by
  unfold OreBound
  rw [hf.ore_eq hG hH hs]
  exact hf.strongColorable hG hH h

/-- The Ore-degree bound passes to every cover of a connected graph. -/
theorem IsCover.oreBound_of_connected {G H : List Edge} {f : Nat → Nat} (hf : IsCover G H f)
    (hG : simpleB G = true) (hH : simpleB H = true) (hc : Connected H) (h : OreBound H) :
    OreBound G := by
  by_cases he : G = []
  · subst he
    exact ⟨fun _ => 0, fun _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  · refine hf.oreBound hG hH (hf.edgeSurj_of_connected hc ?_) h
    cases G with
    | nil => exact absurd rfl he
    | cons e l => exact ⟨e.1, e.2, Or.inl (List.mem_cons_self ..)⟩

/-! ### The surjectivity hypothesis is needed -/

/-- The 5-cycle. -/
def cycle5 : List Edge := [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)]

/-- The disjoint union of the 5-cycle and the star `K_{1,4}`. -/
def cycle5Star : List Edge := cycle5 ++ [(5, 6), (5, 7), (5, 8), (5, 9)]

private theorem adj_star_iff {u v : Nat} (hu : u < 5) : Adj cycle5Star u v ↔ Adj cycle5 u v := by
  have key : ∀ e ∈ [((5 : Nat), (6 : Nat)), (5, 7), (5, 8), (5, 9)], 5 ≤ e.1 ∧ 5 ≤ e.2 := by decide
  unfold Adj cycle5Star
  rw [List.mem_append, List.mem_append]
  constructor
  · rintro ((h | h) | (h | h))
    · exact Or.inl h
    · exact absurd hu (Nat.not_lt.mpr (key _ h).1)
    · exact Or.inr h
    · exact absurd hu (Nat.not_lt.mpr (key _ h).2)
  · rintro (h | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl h)

/-- Without surjectivity on edges the Ore-degree bound need not pass to a cover: the inclusion of
the 5-cycle in `C₅ ⊔ K_{1,4}` is a covering map, the union satisfies the bound (`θ = 5`, six
colours allowed), and the 5-cycle does not (`θ = 4`, four colours allowed, five needed). -/
theorem oreBound_needs_surj : ∃ (G H : List Edge) (f : Nat → Nat), IsCover G H f ∧
    simpleB G = true ∧ simpleB H = true ∧ OreBound H ∧ ¬ OreBound G := by
  have lt5 : ∀ {v}, IsVertex cycle5 v → v < 5 := by
    have key : ∀ e ∈ cycle5, e.1 < 5 ∧ e.2 < 5 := by decide
    rintro v ⟨u, h | h⟩
    · exact (key _ h).1
    · exact (key _ h).2
  refine ⟨cycle5, cycle5Star, fun v => v, ⟨?_, ?_, ?_⟩, by decide, by decide, ?_, ?_⟩
  · exact fun u v h => (adj_star_iff (lt5 ⟨v, h⟩)).mpr h
  · exact fun _ _ _ _ _ h => h
  · exact fun v hv y hy => ⟨y, (adj_star_iff (lt5 hv)).mp hy, rfl⟩
  · exact colorable_of_check _ _ [0, 1, 2, 3, 4, 0, 1, 2, 3] (by decide +kernel)
  · intro h
    have h1 := length_le_of_noTwoFree (noTwoFree_of_check cycle5 (by decide +kernel)) h
    exact absurd h1 (by decide +kernel)

end OreStrong
