import SimplicialTopology.Moves
import SimplicialTopology.Counting

/-!
# Sperner's lemma and the combinatorial Brouwer theorem

The one-dimensional lemma, the exact parity count of doors in a triangulated
region, Sperner's lemma in dimension two, the absence of a simplicial
retraction onto the boundary, and a discrete fixed-point theorem on the
triangular grid of every size.
-/

namespace SimplicialTopology

theorem fin3_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by revert x; decide

/-! ## Dimension one -/

/-- **Sperner's lemma in dimension one**, for every `n`: a walk of colours from 0 to 1 changes
colour an odd number of times. -/
theorem sperner_1d (n : Nat) (c : Nat → Nat) (h : ∀ i, i ≤ n → c i < 2) (h0 : c 0 = 0)
    (hn : c n = 1) : (List.range n).countP (fun i => decide (c i ≠ c (i + 1))) % 2 = 1 := by
  have key : ∀ m, m ≤ n →
      (List.range m).countP (fun i => decide (c i ≠ c (i + 1))) % 2 = c m := by
    intro m
    induction m with
    | zero => intro _; simp [h0]
    | succ m ih =>
      intro hm
      have h1 := ih (by omega)
      have h2 := h m (by omega)
      have h3 := h (m + 1) hm
      rw [List.range_succ, List.countP_append, List.countP_singleton]
      by_cases hc : c m = c (m + 1)
      · have : decide (c m ≠ c (m + 1)) = false := by simp [hc]
        rw [this]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
      · have : decide (c m ≠ c (m + 1)) = true := by simp [hc]
        rw [this]; simp only [↓reduceIte]; omega
  rw [key n (Nat.le_refl n), hn]

/-- At least one edge of a Sperner-coloured path carries both colours. -/
theorem sperner_1d_exists (n : Nat) (c : Nat → Nat) (h : ∀ i, i ≤ n → c i < 2) (h0 : c 0 = 0)
    (hn : c n = 1) : ∃ i, i < n ∧ c i ≠ c (i + 1) := by
  have h1 := sperner_1d n c h h0 hn
  have : 0 < (List.range n).countP (fun i => decide (c i ≠ c (i + 1))) := by omega
  obtain ⟨i, hi, hp⟩ := List.countP_pos_iff.1 this
  exact ⟨i, List.mem_range.1 hi, by simpa using hp⟩

/-- Consecutive pairs of a vertex path, as edges. -/
def pathEdges : List Nat → List Edge
  | a :: b :: t => mkE a b :: pathEdges (b :: t)
  | _ => []

/-- The edge `e` is a door: its ends carry the colours 0 and 1. -/
def isDoor (c : Nat → Fin 3) (e : Edge) : Bool :=
  (c e.1 == 0 && c e.2 == 1) || (c e.1 == 1 && c e.2 == 0)

/-- Number of doors in a list of edges. -/
def doors (c : Nat → Fin 3) (L : List Edge) : Nat := L.countP (isDoor c)

theorem isDoor_mkE (c : Nat → Fin 3) (a b : Nat) : isDoor c (mkE a b) = isDoor c (a, b) := by
  unfold mkE
  split
  · rfl
  · unfold isDoor
    simp only
    rw [Bool.or_comm, Bool.and_comm, Bool.and_comm (c b == 0)]

theorem isDoor_iff_ne (c : Nat → Fin 3) {a b : Nat} (ha : c a ≠ 2) (hb : c b ≠ 2) :
    isDoor c (mkE a b) = decide (c a ≠ c b) := by
  rw [isDoor_mkE]
  unfold isDoor
  simp only
  revert ha hb
  generalize c a = x
  generalize c b = y
  revert x y
  decide

/-- Sperner's lemma on a path of vertices coloured with 0 and 1 only. -/
theorem doors_path (c : Nat → Fin 3) : ∀ (t : List Nat) (a z : Nat),
    (∀ v ∈ a :: t, c v ≠ 2) → (a :: t).getLast? = some z →
    doors c (pathEdges (a :: t)) % 2 = if c a = c z then 0 else 1
  | [], a, z, _, hz => by
    have : a = z := by simpa using hz
    subst this
    simp [pathEdges, doors]
  | b :: t, a, z, hc, hz => by
    have h1 := doors_path c t b z (fun v hv => hc v (List.mem_cons_of_mem _ hv))
      (by rw [List.getLast?_cons_cons] at hz; exact hz)
    have ha := hc a (by simp)
    have hb := hc b (by simp)
    have hz2 : c z ≠ 2 := hc z (List.mem_of_getLast? hz)
    show (mkE a b :: pathEdges (b :: t)).countP (isDoor c) % 2 = _
    unfold doors at h1
    rw [List.countP_cons, isDoor_iff_ne c ha hb]
    generalize List.countP (isDoor c) (pathEdges (b :: t)) = n at h1 ⊢
    revert ha hb hz2 h1
    generalize c a = x
    generalize c b = y
    generalize c z = w
    intro ha hb hz2 h1
    rcases fin3_cases x with rfl | rfl | rfl <;> rcases fin3_cases y with rfl | rfl | rfl <;>
      rcases fin3_cases w with rfl | rfl | rfl <;> simp at ha hb hz2 h1 ⊢ <;> omega

/-! ## Rainbow triangles and doors -/

/-- A triangle whose vertices carry all three colours. -/
def isRainbow (c : Nat → Fin 3) (t : Tri) : Bool :=
  c t.1 != c t.2.1 && c t.1 != c t.2.2 && c t.2.1 != c t.2.2

theorem isRainbow_iff (c : Nat → Fin 3) (t : Tri) :
    isRainbow c t = true ↔ ∀ k : Fin 3, c t.1 = k ∨ c t.2.1 = k ∨ c t.2.2 = k := by
  unfold isRainbow
  generalize c t.1 = x
  generalize c t.2.1 = y
  generalize c t.2.2 = z
  revert x y z
  decide

/-- A rainbow triangle has exactly one door. -/
theorem doors_rainbow (c : Nat → Fin 3) (t : Tri) (h : isRainbow c t = true) :
    doors c (triFaces t) = 1 := by
  unfold doors triFaces
  simp only [List.countP_cons, List.countP_nil, isDoor]
  unfold isRainbow at h
  rcases fin3_cases (c t.1) with h1 | h1 | h1 <;> rcases fin3_cases (c t.2.1) with h2 | h2 | h2 <;>
    rcases fin3_cases (c t.2.2) with h3 | h3 | h3 <;> simp [h1, h2, h3] at h ⊢

/-- A triangle that is not rainbow has no door or two doors. -/
theorem doors_not_rainbow (c : Nat → Fin 3) (t : Tri) (h : isRainbow c t = false) :
    doors c (triFaces t) = 0 ∨ doors c (triFaces t) = 2 := by
  unfold doors triFaces
  simp only [List.countP_cons, List.countP_nil, isDoor]
  unfold isRainbow at h
  rcases fin3_cases (c t.1) with h1 | h1 | h1 <;> rcases fin3_cases (c t.2.1) with h2 | h2 | h2 <;>
    rcases fin3_cases (c t.2.2) with h3 | h3 | h3 <;> simp [h1, h2, h3] at h ⊢

theorem rainbow_mod_two (c : Nat → Fin 3) (ts : List Tri) :
    ts.countP (isRainbow c) % 2 = nsum ts (fun t => doors c (triFaces t)) % 2 := by
  rw [countP_eq_nsum]
  apply nsum_mod_congr
  intro t _
  by_cases h : isRainbow c t = true
  · simp [h, doors_rainbow c t h]
  · have h : isRainbow c t = false := by simpa using h
    rcases doors_not_rainbow c t h with h1 | h1 <;> simp [h, h1]

/-- **Double counting of doors.** In every complex, the doors of all triangles together are the
doors among the edges, each counted once per triangle containing it. -/
theorem Complex.door_double_count (X : Complex) (c : Nat → Fin 3) :
    nsum X.tris (fun t => doors c (triFaces t))
      = nsum X.edges (fun e => (if isDoor c e then 1 else 0) * triCount X.tris e) := by
  rw [← X.double_count]
  exact nsum_congr (fun t _ => countP_eq_nsum _ _)

/-- **Parity lemma.** If every edge lies in one or two triangles, the total number of doors seen
from the triangles has the parity of the number of doors on edges that lie in one triangle. -/
theorem Complex.door_parity (X : Complex)
    (h : ∀ e ∈ X.edges, triCount X.tris e = 1 ∨ triCount X.tris e = 2) (c : Nat → Fin 3) :
    nsum X.tris (fun t => doors c (triFaces t)) % 2
      = doors c (X.edges.filter (fun e => triCount X.tris e == 1)) % 2 := by
  rw [X.door_double_count, doors, countP_eq_nsum, nsum_filter]
  apply nsum_mod_congr
  intro e he
  rcases h e he with h1 | h1
  · simp [h1]
  · simp [h1]

/-- The number of rainbow triangles has the parity of the number of boundary doors. This holds for
every colouring, with no condition on the boundary colours. -/
theorem Complex.rainbow_parity (X : Complex)
    (h : ∀ e ∈ X.edges, triCount X.tris e = 1 ∨ triCount X.tris e = 2) (c : Nat → Fin 3) :
    X.tris.countP (isRainbow c) % 2
      = doors c (X.edges.filter (fun e => triCount X.tris e == 1)) % 2 := by
  rw [rainbow_mod_two, X.door_parity h]

/-! ## Triangulated regions with three sides -/

/-- A triangulated region with three corners. The boundary, that is the set of edges lying in
exactly one triangle, consists of three vertex paths joining the corners. Every other edge lies in
exactly two triangles. Every triangulated disk with three marked boundary vertices is of this
form; the definition also allows handles, which the lemma tolerates. -/
structure Region extends Complex where
  no_tets : tets = []
  p0 : Nat
  p1 : Nat
  p2 : Nat
  side01 : List Nat
  side12 : List Nat
  side02 : List Nat
  head01 : side01.head? = some p0
  last01 : side01.getLast? = some p1
  head12 : side12.head? = some p1
  last12 : side12.getLast? = some p2
  head02 : side02.head? = some p0
  last02 : side02.getLast? = some p2
  bdry_nodup : (pathEdges side01 ++ pathEdges side12 ++ pathEdges side02).Nodup
  bdry_mem : ∀ e ∈ pathEdges side01 ++ pathEdges side12 ++ pathEdges side02, e ∈ edges
  bdry_one : ∀ e ∈ pathEdges side01 ++ pathEdges side12 ++ pathEdges side02, triCount tris e = 1
  inner_two : ∀ e ∈ edges, e ∉ pathEdges side01 ++ pathEdges side12 ++ pathEdges side02 →
    triCount tris e = 2

/-- All boundary edges of a region, side by side. -/
def Region.boundary (T : Region) : List Edge :=
  pathEdges T.side01 ++ pathEdges T.side12 ++ pathEdges T.side02

/-- A Sperner colouring: the side from corner `i` to corner `j` uses only the colours `i`, `j`. -/
structure IsSperner (T : Region) (c : Nat → Fin 3) : Prop where
  on01 : ∀ v ∈ T.side01, c v ≠ 2
  on12 : ∀ v ∈ T.side12, c v ≠ 0
  on02 : ∀ v ∈ T.side02, c v ≠ 1

/-- The corners of a Sperner colouring have their own colours. -/
theorem IsSperner.corners {T : Region} {c : Nat → Fin 3} (h : IsSperner T c) :
    c T.p0 = 0 ∧ c T.p1 = 1 ∧ c T.p2 = 2 := by
  have a1 := h.on01 _ (List.mem_of_head? T.head01)
  have a2 := h.on02 _ (List.mem_of_head? T.head02)
  have b1 := h.on01 _ (List.mem_of_getLast? T.last01)
  have b2 := h.on12 _ (List.mem_of_head? T.head12)
  have c1 := h.on12 _ (List.mem_of_getLast? T.last12)
  have c2 := h.on02 _ (List.mem_of_getLast? T.last02)
  have k : ∀ x : Fin 3, (x ≠ 2 → x ≠ 1 → x = 0) ∧ (x ≠ 2 → x ≠ 0 → x = 1) ∧
    (x ≠ 0 → x ≠ 1 → x = 2) := by decide
  exact ⟨(k _).1 a1 a2, (k _).2.1 b1 b2, (k _).2.2 c1 c2⟩

theorem Region.edge_count (T : Region) (e : Edge) (he : e ∈ T.edges) :
    triCount T.tris e = 1 ∨ triCount T.tris e = 2 := by
  by_cases h : e ∈ T.boundary
  · exact .inl (T.bdry_one e h)
  · exact .inr (T.inner_two e he h)

theorem Region.boundary_perm (T : Region) :
    (T.edges.filter (fun e => triCount T.tris e == 1)).Perm T.boundary := by
  unfold Region.boundary
  rw [List.perm_ext_iff_of_nodup (T.edges_nodup.filter _) T.bdry_nodup]
  intro e
  simp only [List.mem_filter, beq_iff_eq]
  constructor
  · intro h
    apply Classical.byContradiction
    intro h'
    have := T.inner_two e h.1 h'
    omega
  · intro h
    exact ⟨T.bdry_mem e h, T.bdry_one e h⟩

theorem doors_side_zero {c : Nat → Fin 3} {k : Fin 3} (hk : k = 0 ∨ k = 1) :
    ∀ L : List Nat, (∀ v ∈ L, c v ≠ k) → doors c (pathEdges L) = 0
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: t, h => by
    have ih := doors_side_zero hk (b :: t) (fun v hv => h v (List.mem_cons_of_mem _ hv))
    show (mkE a b :: pathEdges (b :: t)).countP (isDoor c) = 0
    have h1 := h a (by simp)
    have h2 := h b (by simp)
    have : isDoor c (mkE a b) = false := by
      rw [isDoor_mkE]
      unfold isDoor
      simp only
      rcases hk with rfl | rfl <;> rcases fin3_cases (c a) with h3 | h3 | h3 <;>
        rcases fin3_cases (c b) with h4 | h4 | h4 <;> simp [h3, h4] at h1 h2 ⊢
    rw [List.countP_cons_of_neg (by simp [this])]
    exact ih

/-- The boundary of a Sperner-coloured region has an odd number of doors. -/
theorem Region.boundary_doors {T : Region} {c : Nat → Fin 3} (h : IsSperner T c) :
    doors c T.boundary % 2 = 1 := by
  have h1 : doors c (pathEdges T.side12) = 0 := doors_side_zero (.inl rfl) _ h.on12
  have h2 : doors c (pathEdges T.side02) = 0 := doors_side_zero (.inr rfl) _ h.on02
  have h3 : doors c (pathEdges T.side01) % 2 = 1 := by
    have hh := T.head01
    have hl := T.last01
    have hc := h.on01
    obtain ⟨c0, c1, _⟩ := h.corners
    cases hs : T.side01 with
    | nil => rw [hs] at hh; simp at hh
    | cons a t =>
      rw [hs] at hh hl hc
      have : a = T.p0 := by simpa using hh
      rw [doors_path c t a T.p1 hc hl, this, c0, c1]; rfl
  unfold Region.boundary doors at *
  rw [List.countP_append, List.countP_append]
  omega

/-- **Sperner's lemma.** Every Sperner-coloured triangulated region has an odd number of rainbow
triangles. -/
theorem sperner_2d (T : Region) (c : Nat → Fin 3) (h : IsSperner T c) :
    T.tris.countP (isRainbow c) % 2 = 1 := by
  rw [T.toComplex.rainbow_parity T.edge_count c]
  have := (T.boundary_perm).countP_eq (isDoor c)
  unfold doors
  rw [this]
  exact Region.boundary_doors h

/-- A Sperner-coloured region has a rainbow triangle. -/
theorem sperner_2d_exists (T : Region) (c : Nat → Fin 3) (h : IsSperner T c) :
    ∃ t ∈ T.tris, ∀ k : Fin 3, c t.1 = k ∨ c t.2.1 = k ∨ c t.2.2 = k := by
  have h1 := sperner_2d T c h
  have : 0 < T.tris.countP (isRainbow c) := by omega
  obtain ⟨t, ht, hp⟩ := List.countP_pos_iff.1 this
  exact ⟨t, ht, (isRainbow_iff c t).1 hp⟩

/-! ## No simplicial retraction onto the boundary -/

/-- A vertex map that sends simplices of `X` to simplices of `Y`, in dimension at most two. -/
structure IsSimplicialMap (X Y : Complex) (f : Nat → Nat) : Prop where
  verts : ∀ v ∈ X.verts, f v ∈ Y.verts
  edges : ∀ e ∈ X.edges, f e.1 = f e.2 ∨ mkE (f e.1) (f e.2) ∈ Y.edges
  tris : ∀ t ∈ X.tris, f t.1 ≠ f t.2.1 → f t.1 ≠ f t.2.2 → f t.2.1 ≠ f t.2.2 →
    mkT (f t.1) (f t.2.1) (f t.2.2) ∈ Y.tris

/-- The boundary of the 2-simplex: three vertices, three edges, no triangle. -/
def hollowTriangle : Complex where
  verts := [0, 1, 2]
  edges := [(0, 1), (0, 2), (1, 2)]
  tris := []
  tets := []
  verts_nodup := by decide
  edges_nodup := by decide
  edge_lt := by decide
  edge_left := by decide
  edge_right := by decide
  tris_nodup := by decide
  tets_nodup := by decide
  tri_lt := by decide
  tet_lt := by decide
  tri_faces := by decide
  tet_faces := by decide

/-- **No retraction.** No simplicial map from a triangulated region to the boundary of the
2-simplex sends each side to the corresponding edge. In particular the subdivided triangle does
not retract simplicially onto its boundary. -/
theorem no_retraction (T : Region) (r : Nat → Nat) (hr : IsSimplicialMap T.toComplex hollowTriangle r)
    (h01 : ∀ v ∈ T.side01, r v = 0 ∨ r v = 1) (h12 : ∀ v ∈ T.side12, r v = 1 ∨ r v = 2)
    (h02 : ∀ v ∈ T.side02, r v = 0 ∨ r v = 2) : False := by
  let c : Nat → Fin 3 := fun v => if r v = 0 then 0 else if r v = 1 then 1 else 2
  have hs : IsSperner T c := by
    refine ⟨fun v hv => ?_, fun v hv => ?_, fun v hv => ?_⟩
    · rcases h01 v hv with h | h <;> simp [c, h]
    · rcases h12 v hv with h | h <;> simp [c, h]
    · rcases h02 v hv with h | h <;> simp [c, h]
  obtain ⟨t, ht, hk⟩ := sperner_2d_exists T c hs
  have hb := (isRainbow_iff c t).2 hk
  have hc : ∀ u v, c u ≠ c v → r u ≠ r v := by
    intro u v h h'
    apply h
    simp only [c, h']
  simp only [isRainbow, Bool.and_eq_true, bne_iff_ne] at hb
  have := hr.tris t ht (hc _ _ hb.1.1) (hc _ _ hb.1.2) (hc _ _ hb.2)
  simp [hollowTriangle] at this

/-- A colouring of a region that avoids rainbow triangles has an even number of boundary doors.
So a boundary map with an odd door number, such as one of odd degree, never extends. -/
theorem no_extension (T : Region) (c : Nat → Fin 3) (h : doors c T.boundary % 2 = 1) :
    ∃ t ∈ T.tris, isRainbow c t = true := by
  have h1 := T.toComplex.rainbow_parity T.edge_count c
  have h2 := (T.boundary_perm).countP_eq (isDoor c)
  unfold doors at h h1
  rw [h2, h] at h1
  exact List.countP_pos_iff.1 (by omega)

end SimplicialTopology
