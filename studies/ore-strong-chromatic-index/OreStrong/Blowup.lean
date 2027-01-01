import OreStrong.Cover

/-!
# The blow-ups `L(a,b,c,d)` as covers of `K_{a+c,b+d}`

`L a b c d` is the blow-up `lift a b c d` of the 8-cycle with class sizes `(a,b,c,d,a,b,c,d)`.
Sending class `i` and class `i + 4` to the same block of `K_{a+c,b+d}` is a covering map.
Everything here holds for all natural numbers `a, b, c, d`; positivity is only needed for the
vertex count, connectedness and the exact Ore-degree.
-/

namespace OreStrong

/-- The 8-cycle blow-up with class sizes `(a,b,c,d,a,b,c,d)`. -/
abbrev L (a b c d : Nat) : List Edge := lift a b c d

/-! ## Blocks of consecutive vertices -/

theorem base_succ : ∀ (w : List Nat) (i : Nat), base w (i + 1) = base w i + nthC w i
  | [], i => by simp [base, nthC]
  | x :: l, 0 => by simp [base, nthC]
  | x :: l, i + 1 => by
    show x + base l (i + 1) = (x + base l i) + nthC l i
    rw [base_succ l i, Nat.add_assoc]

theorem base_mono (w : List Nat) {i j : Nat} (h : i ≤ j) : base w i ≤ base w j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [base_succ]; exact Nat.le_trans ih (Nat.le_add_right _ _)

theorem base_block (w : List Nat) {i j x : Nat} (h : i < j) (hx : x < nthC w i) :
    base w i + x < base w j :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hx _) (by rw [← base_succ]; exact base_mono w h)

/-- Block and position are determined by the vertex. -/
theorem base_inj (w : List Nat) {i j x y : Nat} (hx : x < nthC w i) (hy : y < nthC w j)
    (h : base w i + x = base w j + y) : i = j ∧ x = y := by
  rcases Nat.lt_trichotomy i j with hl | rfl | hl
  · exact absurd (Nat.lt_of_lt_of_le (base_block w hl hx) (Nat.le_add_right _ y))
      (by rw [h]; exact Nat.lt_irrefl _)
  · exact ⟨rfl, Nat.add_left_cancel h⟩
  · exact absurd (Nat.lt_of_lt_of_le (base_block w hl hy) (Nat.le_add_right _ x))
      (by rw [h]; exact Nat.lt_irrefl _)

/-- Every number below `base w n` lies in one of the first `n` blocks. -/
theorem base_surj (w : List Nat) : ∀ (n v : Nat), v < base w n →
    ∃ i x, i < n ∧ x < nthC w i ∧ v = base w i + x
  | 0, v, h => by
    have h0 : base w 0 = 0 := by simp [base]
    rw [h0] at h; exact absurd h (Nat.not_lt_zero v)
  | n + 1, v, h => by
    by_cases hv : v < base w n
    · obtain ⟨i, x, hi, hx, e⟩ := base_surj w n v hv
      exact ⟨i, x, Nat.lt_succ_of_lt hi, hx, e⟩
    · have hv := Nat.not_lt.mp hv
      rw [base_succ] at h
      exact ⟨n, v - base w n, Nat.lt_succ_self n, Nat.sub_lt_left_of_lt_add hv h,
        (Nat.add_sub_cancel' hv).symm⟩

/-! ## Vertices and adjacency of `L a b c d` -/

/-- Vertex number `x` of class `i`. -/
def vtx (a b c d i x : Nat) : Nat := base (wts a b c d) i + x

/-- Classes `i` and `j` are consecutive on the 8-cycle. -/
def cadj (i j : Nat) : Bool := decide (j = (i + 1) % 8) || decide (i = (j + 1) % 8)

theorem mem_L {a b c d : Nat} {e : Edge} : e ∈ L a b c d ↔
    ∃ i x y, i < 8 ∧ x < nthC (wts a b c d) i ∧ y < nthC (wts a b c d) ((i + 1) % 8) ∧
      e = (vtx a b c d i x, vtx a b c d ((i + 1) % 8) y) := by
  unfold L lift vtx
  simp only [List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, x, hx, y, hy, rfl⟩
    exact ⟨i, x, y, hi, hx, hy, rfl⟩
  · rintro ⟨i, x, y, hi, hx, hy, rfl⟩
    exact ⟨i, hi, x, hx, y, hy, rfl⟩

theorem adj_L {a b c d u v : Nat} : Adj (L a b c d) u v ↔
    ∃ i j x y, i < 8 ∧ j < 8 ∧ cadj i j = true ∧ x < nthC (wts a b c d) i ∧
      y < nthC (wts a b c d) j ∧ u = vtx a b c d i x ∧ v = vtx a b c d j y := by
  unfold Adj
  rw [mem_L, mem_L]
  constructor
  · rintro (⟨i, x, y, hi, hx, hy, h⟩ | ⟨i, x, y, hi, hx, hy, h⟩)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ⟨i, _, x, y, hi, Nat.mod_lt _ (by decide), by simp [cadj], hx, hy, rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ⟨_, i, y, x, Nat.mod_lt _ (by decide), hi, by simp [cadj], hy, hx, rfl, rfl⟩
  · rintro ⟨i, j, x, y, hi, hj, hc, hx, hy, rfl, rfl⟩
    simp only [cadj, Bool.or_eq_true, decide_eq_true_eq] at hc
    rcases hc with rfl | rfl
    · exact Or.inl ⟨i, x, y, hi, hx, hy, rfl⟩
    · exact Or.inr ⟨j, y, x, hj, hy, hx, rfl⟩

/-- Two vertices are adjacent exactly when their classes are consecutive. -/
theorem adj_vtx {a b c d i j x y : Nat} (hi : i < 8) (hj : j < 8)
    (hx : x < nthC (wts a b c d) i) (hy : y < nthC (wts a b c d) j) :
    Adj (L a b c d) (vtx a b c d i x) (vtx a b c d j y) ↔ cadj i j = true := by
  rw [adj_L]
  constructor
  · rintro ⟨i', j', x', y', _, _, hc, hx', hy', h1, h2⟩
    rw [(base_inj _ hx hx' h1).1, (base_inj _ hy hy' h2).1]
    exact hc
  · exact fun hc => ⟨i, j, x, y, hi, hj, hc, hx, hy, rfl, rfl⟩

/-- `L a b c d` is a simple graph. -/
theorem L_simple (a b c d : Nat) : simpleB (L a b c d) = true := by
  rw [simpleB_iff]
  have irr : ∀ i, i < 8 → (i + 1) % 8 ≠ i := by decide
  have two : ∀ i, i < 8 → ((i + 1) % 8 + 1) % 8 ≠ i := by decide
  constructor
  · unfold L lift
    simp only [List.pairwise_flatMap, List.pairwise_map]
    refine ⟨fun i hi => ⟨fun x hx => ?_, ?_⟩, ?_⟩
    · refine List.Pairwise.imp_of_mem ?_ (pairwise_lt_range _)
      intro y y' hy hy' hl hs
      rw [List.mem_range] at hi hx hy hy'
      rcases hs with ⟨_, h⟩ | ⟨h, _⟩
      · exact Nat.ne_of_lt hl (Nat.add_left_cancel h)
      · exact irr i hi (base_inj _ hx hy' h).1.symm
    · refine List.Pairwise.imp_of_mem ?_ (pairwise_lt_range _)
      intro x x' hx hx' hl e he f hf hs
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp he
      obtain ⟨y', hy', rfl⟩ := List.mem_map.mp hf
      rw [List.mem_range] at hi hx hx' hy hy'
      rcases hs with ⟨h, _⟩ | ⟨h, _⟩
      · exact Nat.ne_of_lt hl (Nat.add_left_cancel h)
      · exact irr i hi (base_inj _ hx hy' h).1.symm
    · refine List.Pairwise.imp_of_mem ?_ (pairwise_lt_range _)
      intro i j hi hj hl e he f hf hs
      simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hi hj he hf
      obtain ⟨x, hx, y, hy, rfl⟩ := he
      obtain ⟨x', hx', y', hy', rfl⟩ := hf
      rcases hs with ⟨h, _⟩ | ⟨h, h'⟩
      · exact Nat.ne_of_lt hl (base_inj _ hx hx' h).1
      · have e1 := (base_inj _ hx hy' h).1
        have e2 := (base_inj _ hy hx' h').1
        rw [← e2] at e1
        exact two i hi e1.symm
  · intro e he h
    obtain ⟨i, x, y, hi, hx, hy, rfl⟩ := mem_L.mp he
    exact irr i hi (base_inj _ hx hy h).1.symm

/-- `L a b c d` has `2(a+c)(b+d)` edges. -/
theorem L_length (a b c d : Nat) : (L a b c d).length = 2 * ((a + c) * (b + d)) := by
  unfold L lift
  simp only [List.length_flatMap, List.length_map, List.length_range, sum_const_range]
  show a * b + (b * c + (c * d + (d * a + (a * b + (b * c + (c * d + (d * a + 0))))))) = _
  rw [Nat.two_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm c b, Nat.mul_comm a d]
  simp only [Nat.add_zero, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

/-! ## Bipartition and class of a vertex -/

/-- The number of blocks that start at or before a vertex of class `i` is `i + 1`. -/
theorem class_count {a b c d i x : Nat} (hi : i < 8) (hx : x < nthC (wts a b c d) i) :
    ((List.range 8).filter (fun j => decide (base (wts a b c d) j ≤ vtx a b c d i x))).length
      = i + 1 := by
  have h1 : (List.range 8).filter (fun j => decide (base (wts a b c d) j ≤ vtx a b c d i x)) =
      (List.range 8).filter (fun j => decide (j ≤ i)) := by
    apply List.filter_congr
    intro j _
    apply decide_eq_decide.mpr
    constructor
    · intro h
      rcases Nat.lt_or_ge i j with hl | hl
      · exact absurd (Nat.lt_of_lt_of_le (base_block _ hl hx) h) (Nat.lt_irrefl _)
      · exact hl
    · exact fun h => Nat.le_trans (base_mono _ h) (Nat.le_add_right _ _)
  rw [h1]
  exact (by decide : ∀ i, i < 8 →
    ((List.range 8).filter (fun j => decide (j ≤ i))).length = i + 1) i hi

theorem liftSide_vtx {a b c d i x : Nat} (hi : i < 8) (hx : x < nthC (wts a b c d) i) :
    liftSide a b c d (vtx a b c d i x) = decide ((i + 1) % 2 = 0) := by
  unfold liftSide
  simp only [class_count hi hx]

/-- `L a b c d` is bipartite, with the parity of the class as 2-colouring. -/
theorem L_bipartite (a b c d : Nat) : bipartiteB (L a b c d) (liftSide a b c d) = true := by
  unfold bipartiteB
  rw [List.all_eq_true]
  intro e he
  obtain ⟨i, x, y, hi, hx, hy, rfl⟩ := mem_L.mp he
  simp only [liftSide_vtx hi hx, liftSide_vtx (Nat.mod_lt _ (by decide)) hy]
  exact (by decide : ∀ i, i < 8 → (!decide (decide ((i + 1) % 2 = 0) =
    decide (((i + 1) % 8 + 1) % 2 = 0))) = true) i hi

/-! ## The covering map onto `K_{a+c,b+d}` -/

/-- Block of `K_{a+c,b+d}` that receives class `i`.  The blocks have sizes `(a, c, b, d)`. -/
def quo (i : Nat) : Nat := nthC [0, 2, 1, 3, 0, 2, 1, 3] i

/-- Class of the vertex `v`. -/
def cls (a b c d v : Nat) : Nat :=
  ((List.range 8).filter (fun j => decide (base (wts a b c d) j ≤ v))).length - 1

/-- The covering map: position `x` of class `i` goes to position `x` of block `quo i`. -/
def proj (a b c d v : Nat) : Nat :=
  base [a, c, b, d] (quo (cls a b c d v)) + (v - base (wts a b c d) (cls a b c d v))

theorem proj_vtx {a b c d i x : Nat} (hi : i < 8) (hx : x < nthC (wts a b c d) i) :
    proj a b c d (vtx a b c d i x) = base [a, c, b, d] (quo i) + x := by
  have h : cls a b c d (vtx a b c d i x) = i := by
    unfold cls; rw [class_count hi hx]; rfl
  unfold proj
  rw [h]
  unfold vtx
  rw [Nat.add_sub_cancel_left]

theorem quo_size (a b c d : Nat) : ∀ i, i < 8 →
    nthC [a, c, b, d] (quo i) = nthC (wts a b c d) i
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
  | n + 8, h => absurd h (Nat.not_lt.mpr (Nat.le_add_left 8 n))

theorem adj_complete {p q s t : Nat} : Adj (complete p q) s t ↔
    (s < p ∧ p ≤ t ∧ t < p + q) ∨ (t < p ∧ p ≤ s ∧ s < p + q) := by
  have key : ∀ s t, (s, t) ∈ complete p q ↔ (s < p ∧ p ≤ t ∧ t < p + q) := by
    intro s t
    rw [mem_complete]
    constructor
    · rintro ⟨x, y, hx, hy, h⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ⟨hx, Nat.le_add_right _ _, Nat.add_lt_add_left hy _⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨s, t - p, h1, Nat.sub_lt_left_of_lt_add h2 h3,
        by rw [Nat.add_sub_cancel' h2]⟩
  unfold Adj
  rw [key, key]

theorem base_two (a b c d : Nat) : base [a, c, b, d] 2 = a + c := rfl

theorem base_four (a b c d : Nat) : base [a, c, b, d] 4 = (a + c) + (b + d) := by
  show a + (c + (b + (d + 0))) = _
  rw [Nat.add_zero, Nat.add_assoc]

private theorem block_low {a b c d r x : Nat} (hr : r < 2) (hx : x < nthC [a, c, b, d] r) :
    base [a, c, b, d] r + x < a + c := by
  rw [← base_two a b c d]; exact base_block _ hr hx

private theorem block_high {a b c d r x : Nat} (hr : 2 ≤ r) (hr4 : r < 4)
    (hx : x < nthC [a, c, b, d] r) :
    a + c ≤ base [a, c, b, d] r + x ∧ base [a, c, b, d] r + x < (a + c) + (b + d) := by
  rw [← base_four a b c d, ← base_two a b c d]
  exact ⟨Nat.le_trans (base_mono _ hr) (Nat.le_add_right _ _), base_block _ hr4 hx⟩

private theorem quo_sides {i j : Nat} (hi : i < 8) (hj : j < 8) (h : cadj i j = true) :
    (quo i < 2 ∧ 2 ≤ quo j ∧ quo j < 4) ∨ (quo j < 2 ∧ 2 ≤ quo i ∧ quo i < 4) :=
  ((by decide : ∀ i, i < 8 → ∀ j, j < 8 → ¬ cadj i j = true ∨
    ((quo i < 2 ∧ 2 ≤ quo j ∧ quo j < 4) ∨ (quo j < 2 ∧ 2 ≤ quo i ∧ quo i < 4)))
    i hi j hj).resolve_left fun h' => h' h

private theorem quo_inj {i j j' : Nat} (hi : i < 8) (hj : j < 8) (hj' : j' < 8)
    (h : cadj i j = true) (h' : cadj i j' = true) (hq : quo j = quo j') : j = j' :=
  ((by decide : ∀ i, i < 8 → ∀ j, j < 8 → ∀ j', j' < 8 →
    ¬ (cadj i j = true ∧ cadj i j' = true ∧ quo j = quo j') ∨ j = j')
    i hi j hj j' hj').resolve_left fun hn => hn ⟨h, h', hq⟩

private theorem quo_surj : ∀ i, i < 8 → ∀ r, r < 4 →
    ((quo i < 2 ∧ 2 ≤ r) ∨ (2 ≤ quo i ∧ r < 2)) →
    ∃ j, j < 8 ∧ cadj i j = true ∧ quo j = r := by decide

private theorem quo_onto : ∀ r, r < 4 → ∃ i, i < 8 ∧ quo i = r := by decide

/-- `proj` is a covering map from `L a b c d` to `K_{a+c,b+d}`. -/
theorem L_cover (a b c d : Nat) :
    IsCover (L a b c d) (complete (a + c) (b + d)) (proj a b c d) := by
  constructor
  · intro u v h
    obtain ⟨i, j, x, y, hi, hj, hc, hx, hy, rfl, rfl⟩ := adj_L.mp h
    rw [proj_vtx hi hx, proj_vtx hj hy, adj_complete]
    rw [← quo_size a b c d i hi] at hx
    rw [← quo_size a b c d j hj] at hy
    rcases quo_sides hi hj hc with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨block_low h1 hx, block_high h2 h3 hy⟩
    · exact Or.inr ⟨block_low h1 hy, block_high h2 h3 hx⟩
  · intro v u u' h h' he
    obtain ⟨i, j, x, y, hi, hj, hc, hx, hy, rfl, rfl⟩ := adj_L.mp h
    obtain ⟨i', j', x', y', hi', hj', hc', hx', hy', hv, rfl⟩ := adj_L.mp h'
    have hii := (base_inj _ hx hx' hv).1
    subst hii
    rw [proj_vtx hj hy, proj_vtx hj' hy'] at he
    have hq := base_inj _ (by rw [quo_size a b c d j hj]; exact hy)
      (by rw [quo_size a b c d j' hj']; exact hy') he
    have hjj := quo_inj hi hj hj' hc hc' hq.1
    rw [hjj, hq.2]
  · rintro v ⟨u, h⟩ z hz
    obtain ⟨i, j, x, y, hi, hj, hc, hx, hy, rfl, rfl⟩ := adj_L.mp h
    rw [proj_vtx hi hx, adj_complete] at hz
    have hx' := hx
    rw [← quo_size a b c d i hi] at hx'
    have hz4 : z < base [a, c, b, d] 4 := by
      rw [base_four]
      rcases hz with ⟨_, _, h⟩ | ⟨h, _, _⟩
      · exact h
      · exact Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)
    obtain ⟨r, t, hr, ht, rfl⟩ := base_surj _ 4 z hz4
    have hside : (quo i < 2 ∧ 2 ≤ r) ∨ (2 ≤ quo i ∧ r < 2) := by
      rcases hz with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
      · refine Or.inl ⟨Nat.lt_of_not_le fun hl => ?_, Nat.le_of_not_lt fun hl => ?_⟩
        · rcases quo_sides hi hj hc with ⟨h3, _⟩ | ⟨_, h3, h4⟩
          · exact absurd h3 (Nat.not_lt.mpr hl)
          · exact absurd h1 (Nat.not_lt.mpr (block_high h3 h4 hx').1)
        · exact absurd (block_low hl ht) (Nat.not_lt.mpr h2)
      · refine Or.inr ⟨Nat.le_of_not_lt fun hl => ?_, Nat.lt_of_not_le fun hl => ?_⟩
        · exact absurd (block_low hl hx') (Nat.not_lt.mpr h2)
        · exact absurd h1 (Nat.not_lt.mpr (block_high hl hr ht).1)
    obtain ⟨k, hk, hck, hqk⟩ := quo_surj i hi r hr hside
    subst hqk
    rw [quo_size a b c d k hk] at ht
    exact ⟨vtx a b c d k t, (adj_vtx hi hk hx ht).mpr hck, proj_vtx hk ht⟩

/-- `proj` reaches every edge of `K_{a+c,b+d}`. -/
theorem L_edgeSurj (a b c d : Nat) :
    EdgeSurj (L a b c d) (complete (a + c) (b + d)) (proj a b c d) := by
  have half : ∀ s t, s < a + c → a + c ≤ t → t < (a + c) + (b + d) →
      ∃ u v, Adj (L a b c d) u v ∧ proj a b c d u = s ∧ proj a b c d v = t := by
    intro s t h1 h2 h3
    obtain ⟨r, x, hr, hx, rfl⟩ := base_surj [a, c, b, d] 4 s (by
      rw [base_four]; exact Nat.lt_of_lt_of_le h1 (Nat.le_add_right _ _))
    obtain ⟨r', y, hr', hy, rfl⟩ := base_surj [a, c, b, d] 4 t (by rw [base_four]; exact h3)
    have hr2 : r < 2 := Nat.lt_of_not_le fun hl =>
      absurd h1 (Nat.not_lt.mpr (block_high hl hr hx).1)
    have hr2' : 2 ≤ r' := Nat.le_of_not_lt fun hl =>
      absurd (block_low hl hy) (Nat.not_lt.mpr h2)
    obtain ⟨i, hi, rfl⟩ := quo_onto r hr
    obtain ⟨j, hj, hc, rfl⟩ := quo_surj i hi r' hr' (Or.inl ⟨hr2, hr2'⟩)
    rw [quo_size a b c d i hi] at hx
    rw [quo_size a b c d j hj] at hy
    exact ⟨_, _, (adj_vtx hi hj hx hy).mpr hc, proj_vtx hi hx, proj_vtx hj hy⟩
  intro s t h
  rcases adj_complete.mp h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact half s t h1 h2 h3
  · obtain ⟨u, v, h, hu, hv⟩ := half t s h1 h2 h3
    exact ⟨v, u, h.symm, hv, hu⟩

end OreStrong
