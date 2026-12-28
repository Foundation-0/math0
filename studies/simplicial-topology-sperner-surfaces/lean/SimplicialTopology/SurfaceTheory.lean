import SimplicialTopology.Counting

/-!
# Closed surfaces: orientability, Betti numbers over every field, and torsion

A closed surface here is a 2-complex in which every edge lies in exactly two
triangles. For the connected ones, the theorems below compute all Betti
numbers over every field and the whole torsion of the first integer homology
group from the Euler characteristic and orientability alone.
-/

namespace SimplicialTopology

open Lean.Grind (CommRing Field)

attribute [local instance] Lean.Grind.Ring.intCast

/-! ## More on finite sums -/

section Sums

variable {R : Type} [CommRing R] {ι : Type}

theorem lsum_perm {L M : List ι} (h : L.Perm M) (f : ι → R) : lsum L f = lsum M f := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp only [lsum_cons, ih]
  | swap a b t => simp only [lsum_cons]; grind
  | trans _ _ h1 h2 => rw [h1, h2]

theorem lsum_filter {L : List ι} {p : ι → Bool} {f : ι → R} (h : ∀ a ∈ L, p a = false → f a = 0) :
    lsum (L.filter p) f = lsum L f := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    have ih := ih (fun b hb => h b (by simp [hb]))
    by_cases hp : p a = true
    · rw [List.filter_cons_of_pos hp, lsum_cons, lsum_cons, ih]
    · have h0 := h a (by simp) (by simpa using hp)
      rw [List.filter_cons_of_neg hp, lsum_cons, ih, h0]; grind

theorem bd2_congr {ts : List Tri} {z w : Tri → R} (h : ∀ t ∈ ts, z t = w t) (e : Edge) :
    bd2 ts z e = bd2 ts w e := lsum_congr (fun t ht => by rw [h t ht])

theorem bd2_sub_smul (ts : List Tri) (z w : Tri → R) (k : R) (e : Edge) :
    bd2 ts (fun t => z t - k * w t) e = bd2 ts z e - k * bd2 ts w e := by
  unfold bd2
  rw [← lsum_mul_left, ← lsum_sub]
  exact lsum_congr (fun t _ => by grind)

theorem bd2_smul (ts : List Tri) (w : Tri → R) (k : R) (e : Edge) :
    bd2 ts (fun t => k * w t) e = k * bd2 ts w e := by
  unfold bd2
  rw [← lsum_mul_left]
  exact lsum_congr (fun t _ => by grind)

theorem bd1_smul (es : List Edge) (w : Edge → R) (k : R) (v : Nat) :
    bd1 es (fun e => k * w e) v = k * bd1 es w v := by
  unfold bd1
  rw [← lsum_mul_left]
  exact lsum_congr (fun t _ => by grind)

/-- The incidence number of a triangle and one of its edges is `1` or `-1`. -/
theorem inc2_unit {t : Tri} (h : t.1 < t.2.1 ∧ t.2.1 < t.2.2) {e : Edge} (he : e ∈ triFaces t) :
    (inc2 t e : R) = 1 ∨ (inc2 t e : R) = -1 := by
  obtain ⟨a, b, c⟩ := t
  simp only [triFaces, List.mem_cons, List.not_mem_nil, or_false] at he h
  unfold inc2
  simp only
  have n1 : a ≠ b := by omega
  have n2 : b ≠ c := by omega
  rcases he with rfl | rfl | rfl
  · left; simp only [ind, Prod.mk.injEq, eq_false n1.symm, eq_false n2.symm]; simp; grind
  · right; simp only [ind, Prod.mk.injEq, eq_false n1, eq_false n2.symm]; simp; grind
  · left; simp only [ind, Prod.mk.injEq, eq_false n1, eq_false n2]; simp; grind

/-- A subset closed under addition and under multiplication by ring elements. -/
structure IsIdeal (I : R → Prop) : Prop where
  zero : I 0
  add : ∀ a b, I a → I b → I (a + b)
  smul : ∀ c a, I a → I (c * a)

theorem isIdeal_zero : IsIdeal (fun a : R => a = 0) where
  zero := rfl
  add := by intro a b ha hb; rw [ha, hb]; grind
  smul := by intro c a ha; rw [ha]; grind

theorem isIdeal_dvd (n : Int) : IsIdeal (fun a : Int => n ∣ a) where
  zero := Int.dvd_zero n
  add := fun _ _ ha hb => Int.dvd_add ha hb
  smul := fun _ _ ha => Int.dvd_mul_of_dvd_right ha

end Sums

/-! ## Closed surfaces -/

/-- A closed triangulated surface in the weak sense (a closed 2-pseudomanifold): no tetrahedra,
and every edge lies in exactly two triangles. -/
structure ClosedSurface extends Complex where
  no_tets : tets = []
  two : ∀ e ∈ edges, triCount tris e = 2

/-- Every edge is shared by exactly two triangles, and only these two contribute to a boundary. -/
theorem ClosedSurface.two_tris (S : ClosedSurface) {e : Edge} (he : e ∈ S.edges) :
    ∃ t s, t ∈ S.tris ∧ s ∈ S.tris ∧ t ≠ s ∧ e ∈ triFaces t ∧ e ∈ triFaces s ∧
      ∀ u ∈ S.tris, e ∈ triFaces u → u = t ∨ u = s := by
  have h := S.two e he
  unfold triCount at h
  rw [List.countP_eq_length_filter] at h
  have hn := S.tris_nodup.filter (fun t => decide (e ∈ triFaces t))
  have hm : ∀ u, u ∈ S.tris.filter (fun t => decide (e ∈ triFaces t)) ↔
      u ∈ S.tris ∧ e ∈ triFaces u := by intro u; simp
  match hf : S.tris.filter (fun t => decide (e ∈ triFaces t)), h with
  | [t, s], _ =>
    rw [hf] at hn hm
    have ht := (hm t).1 (by simp)
    have hs := (hm s).1 (by simp)
    refine ⟨t, s, ht.1, hs.1, ?_, ht.2, hs.2, ?_⟩
    · intro hts; subst hts; simp at hn
    · intro u hu heu
      simpa using (hm u).2 ⟨hu, heu⟩

/-- The boundary coefficient at an edge shared by two triangles. -/
theorem ClosedSurface.bd2_at {R : Type} [CommRing R] (S : ClosedSurface) {t s : Tri}
    (ht : t ∈ S.tris) (hs : s ∈ S.tris) (hts : t ≠ s) {e : Edge} (het : e ∈ triFaces t)
    (hes : e ∈ triFaces s) (z : Tri → R) :
    bd2 S.tris z e = z t * inc2 t e + z s * inc2 s e := by
  have he : e ∈ S.edges := S.tri_faces t ht e het
  obtain ⟨t', s', _, _, _, _, _, hall⟩ := S.two_tris he
  have hp : (S.tris.filter (fun u => decide (e ∈ triFaces u))).Perm [t, s] := by
    rw [List.perm_ext_iff_of_nodup (S.tris_nodup.filter _) (by simp [hts])]
    intro u
    simp only [List.mem_filter, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨hu, heu⟩
      have h1 := hall t ht het
      have h2 := hall s hs hes
      have h3 := hall u hu heu
      grind
    · rintro (rfl | rfl)
      · exact ⟨ht, het⟩
      · exact ⟨hs, hes⟩
  unfold bd2
  rw [← lsum_filter (p := fun u => decide (e ∈ triFaces u))
    (fun u _ hu => by rw [inc2_eq_zero (by simpa using hu)]; grind), lsum_perm hp,
    lsum_cons, lsum_cons, lsum_nil]
  grind

/-- **Double counting on a closed surface:** `3 f₂ = 2 f₁`. -/
theorem ClosedSurface.three_f2 (S : ClosedSurface) : 3 * S.tris.length = 2 * S.edges.length := by
  have h := S.double_count (fun _ => 1)
  have h1 : nsum S.tris (fun t => nsum (triFaces t) (fun _ => 1)) = 3 * S.tris.length := by
    rw [← nsum_const]
    exact nsum_congr (fun t _ => rfl)
  have h2 : nsum S.edges (fun e => 1 * triCount S.tris e) = 2 * S.edges.length := by
    rw [← nsum_const]
    exact nsum_congr (fun e he => by rw [S.two e he])
  omega

/-- A closed surface has an even number of triangles. -/
theorem ClosedSurface.f2_even (S : ClosedSurface) : 2 ∣ S.tris.length := by
  have := S.three_f2; omega

/-- The number of edges of a closed surface is divisible by three. -/
theorem ClosedSurface.three_dvd_f1 (S : ClosedSurface) : 3 ∣ S.edges.length := by
  have := S.three_f2; omega

/-- On a closed surface, vertices and Euler characteristic fix the other face counts. -/
theorem ClosedSurface.face_counts (S : ClosedSurface) :
    (S.edges.length : Int) = 3 * (S.verts.length - S.chi) ∧
      (S.tris.length : Int) = 2 * (S.verts.length - S.chi) := by
  have h := S.three_f2
  have h3 : S.tets.length = 0 := by rw [S.no_tets]; rfl
  unfold Complex.chi
  omega

/-- A simple graph on `n` vertices has at most `n (n - 1) / 2` edges. -/
theorem Graph.edges_le (G : Graph) :
    2 * G.edges.length + G.verts.length ≤ G.verts.length * G.verts.length := by
  let all := G.verts.flatMap (fun a => G.verts.map (fun b => (a, b)))
  have hall : all.length = G.verts.length * G.verts.length := by
    have : ∀ L : List Nat, (L.flatMap (fun a => G.verts.map (fun b => (a, b)))).length
        = L.length * G.verts.length := by
      intro L
      induction L with
      | nil => simp
      | cons a t ih => rw [List.flatMap_cons, List.length_append, ih, List.length_map,
          List.length_cons, Nat.add_mul]; omega
    exact this G.verts
  let big := G.edges ++ (G.edges.map (fun e => (e.2, e.1)) ++ G.verts.map (fun v => (v, v)))
  have hn : big.Nodup := by
    simp only [big]
    rw [List.nodup_append, List.nodup_append]
    refine ⟨G.edges_nodup, ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
      exact List.Pairwise.imp (fun h h' => h (Prod.ext (Prod.mk.inj h').2 (Prod.mk.inj h').1))
        G.edges_nodup
    · rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
      exact List.Pairwise.imp (fun h h' => h (Prod.mk.inj h').1) G.verts_nodup
    · intro a ha b hb hab
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 ha
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hb
      have := G.edge_lt e he
      have h := Prod.mk.inj hab
      omega
    · intro a ha b hb hab
      have h1 := G.edge_lt a ha
      rcases List.mem_append.1 hb with hb | hb
      · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hb
        have := G.edge_lt e he
        rw [hab] at h1; simp only at h1; omega
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hb
        rw [hab] at h1; simp only at h1; omega
  have hsub : ∀ p ∈ big, p ∈ all := by
    intro p hp
    have key : p.1 ∈ G.verts ∧ p.2 ∈ G.verts := by
      rcases List.mem_append.1 hp with hp | hp
      · exact ⟨G.edge_left p hp, G.edge_right p hp⟩
      · rcases List.mem_append.1 hp with hp | hp
        · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hp
          exact ⟨G.edge_right e he, G.edge_left e he⟩
        · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hp
          exact ⟨hv, hv⟩
    exact List.mem_flatMap.2 ⟨p.1, key.1, List.mem_map.2 ⟨p.2, key.2, rfl⟩⟩
  have hle := hn.length_le_of_subset hsub
  have hb : big.length = G.edges.length + (G.edges.length + G.verts.length) := by
    simp only [big, List.length_append, List.length_map]
  omega

/-- **Vertex bound for closed surfaces:** `6 (f₀ - χ) ≤ f₀ (f₀ - 1)`. -/
theorem ClosedSurface.vertex_bound (S : ClosedSurface) :
    6 * ((S.verts.length : Int) - S.chi) + S.verts.length ≤ S.verts.length * S.verts.length := by
  have h1 := S.face_counts.1
  have h2 := S.toGraph.edges_le
  have h3 : ((S.verts.length * S.verts.length : Nat) : Int)
      = (S.verts.length : Int) * S.verts.length := Int.natCast_mul _ _
  omega

/-- A nonempty closed surface with Euler characteristic at most zero has at least 7 vertices. -/
theorem ClosedSurface.seven_vertices (S : ClosedSurface) (h : S.chi ≤ 0) (h0 : S.verts ≠ []) :
    7 ≤ S.verts.length := by
  have hb := S.vertex_bound
  have hp : 0 < S.verts.length := List.length_pos_iff.2 h0
  apply Classical.byContradiction
  intro hlt
  have : S.verts.length = 1 ∨ S.verts.length = 2 ∨ S.verts.length = 3 ∨ S.verts.length = 4 ∨
    S.verts.length = 5 ∨ S.verts.length = 6 := by omega
  rcases this with h | h | h | h | h | h <;> rw [h] at hb <;> omega

/-- A closed surface with a triangle and Euler characteristic at most one has at least 6
vertices. -/
theorem ClosedSurface.six_vertices (S : ClosedSurface) (h : S.chi ≤ 1) (h0 : S.tris ≠ []) :
    6 ≤ S.verts.length := by
  have hb := S.vertex_bound
  have hf := S.face_counts.2
  have hp : 0 < S.tris.length := List.length_pos_iff.2 h0
  apply Classical.byContradiction
  intro hlt
  have : S.verts.length = 0 ∨ S.verts.length = 1 ∨ S.verts.length = 2 ∨ S.verts.length = 3 ∨
    S.verts.length = 4 ∨ S.verts.length = 5 := by omega
  rcases this with h | h | h | h | h | h <;> rw [h] at hb hf <;> omega

/-! ## Connectedness -/

/-- Two triangles joined by a chain in which neighbours share an edge satisfying `P`. -/
inductive Linked (ts : List Tri) (P : Edge → Prop) : Tri → Tri → Prop
  | refl (t : Tri) : Linked ts P t t
  | step {t s r : Tri} (e : Edge) : Linked ts P t s → s ∈ ts → r ∈ ts → P e → e ∈ triFaces s →
      e ∈ triFaces r → Linked ts P t r

/-- Two vertices joined by a path of edges. -/
inductive Graph.Reach (G : Graph) : Nat → Nat → Prop
  | refl (v : Nat) : Graph.Reach G v v
  | fwd {v : Nat} (e : Edge) : Graph.Reach G v e.1 → e ∈ G.edges → Graph.Reach G v e.2
  | bwd {v : Nat} (e : Edge) : Graph.Reach G v e.2 → e ∈ G.edges → Graph.Reach G v e.1

theorem Graph.Reach.trans {G : Graph} {u v w : Nat} (h1 : G.Reach u v) (h2 : G.Reach v w) :
    G.Reach u w := by
  induction h2 with
  | refl => exact h1
  | fwd e _ he ih => exact .fwd e ih he
  | bwd e _ he ih => exact .bwd e ih he

/-- A connected nonempty graph. -/
def Graph.Connected (G : Graph) : Prop := ∃ r ∈ G.verts, ∀ v ∈ G.verts, G.Reach r v

/-- The three vertices of a triangle. -/
def triVerts (t : Tri) : List Nat := [t.1, t.2.1, t.2.2]

/-- A closed surface is connected when any triangle can be reached from a first one through common
edges, and every vertex lies on a triangle. -/
def ClosedSurface.Connected (S : ClosedSurface) : Prop :=
  ∃ t ∈ S.tris, (∀ s ∈ S.tris, Linked S.tris (fun _ => True) t s) ∧
    ∀ v ∈ S.verts, ∃ s ∈ S.tris, v ∈ triVerts s

/-- Around every vertex the triangles form one closed ring, so the surface is a manifold. -/
def ClosedSurface.IsManifold (S : ClosedSurface) : Prop :=
  ∀ v ∈ S.verts, ∃ t ∈ S.tris, v ∈ triVerts t ∧
    ∀ s ∈ S.tris, v ∈ triVerts s → Linked S.tris (fun e => v = e.1 ∨ v = e.2) t s

theorem ClosedSurface.connected_graph {S : ClosedSurface} (h : S.Connected) :
    S.toGraph.Connected := by
  obtain ⟨t0, ht0, hl, hv⟩ := h
  have inside : ∀ t ∈ S.tris, ∀ u ∈ triVerts t, ∀ w ∈ triVerts t, S.toGraph.Reach u w := by
    intro t ht u hu w hw
    have e1 := S.tri_faces t ht (t.1, t.2.1) (by simp [triFaces])
    have e2 := S.tri_faces t ht (t.2.1, t.2.2) (by simp [triFaces])
    have r1 : S.toGraph.Reach t.1 t.2.1 := .fwd _ (.refl _) e1
    have r2 : S.toGraph.Reach t.2.1 t.2.2 := .fwd _ (.refl _) e2
    have r3 : S.toGraph.Reach t.2.1 t.1 := .bwd (t.1, t.2.1) (.refl _) e1
    have r4 : S.toGraph.Reach t.2.2 t.2.1 := .bwd (t.2.1, t.2.2) (.refl _) e2
    have to : S.toGraph.Reach u t.2.1 := by
      simp only [triVerts, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl
      · exact r1
      · exact .refl _
      · exact r4
    refine to.trans ?_
    simp only [triVerts, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact r3
    · exact .refl _
    · exact r2
  have ends : ∀ (t : Tri) (e : Edge), e ∈ triFaces t → e.1 ∈ triVerts t := by
    intro t e he
    simp only [triFaces, triVerts, List.mem_cons, List.not_mem_nil, or_false] at he ⊢
    rcases he with rfl | rfl | rfl <;> simp
  have reach : ∀ s, Linked S.tris (fun _ => True) t0 s → s ∈ S.tris → ∀ v ∈ triVerts s,
      S.toGraph.Reach t0.1 v := by
    intro s hs
    induction hs with
    | refl => intro hs v hv; exact inside t0 hs _ (by simp [triVerts]) v hv
    | step e _ hs hr _ he1 he2 ih =>
      intro _ v hv
      exact (ih hs e.1 (ends _ e he1)).trans (inside _ hr _ (ends _ e he2) v hv)
  refine ⟨t0.1, S.edge_left _ (S.tri_faces t0 ht0 (t0.1, t0.2.1) (by simp [triFaces])), ?_⟩
  intro v hv'
  obtain ⟨s, hs, hvs⟩ := hv v hv'
  exact reach s (hl s hs) hs v hvs

/-! ## Zeroth Betti number -/

section Betti0

variable {K : Type} [Field K]

/-- The coefficients of a boundary add up to zero. -/
theorem lsum_bd1 (G : Graph) (z : Edge → K) : lsum G.verts (bd1 G.edges z) = 0 := by
  unfold bd1
  rw [lsum_comm]
  apply lsum_eq_zero
  intro e he
  rw [lsum_mul_left]
  have h1 : lsum G.verts (fun v => (ind v e.2 : K) * 1) = 1 :=
    lsum_ind G.verts_nodup (G.edge_right e he) (fun _ => 1)
  have h2 : lsum G.verts (fun v => (ind v e.1 : K) * 1) = 1 :=
    lsum_ind G.verts_nodup (G.edge_left e he) (fun _ => 1)
  have h3 : lsum G.verts (fun v => (inc1 e v : K)) = 0 := by
    have : lsum G.verts (fun v => (inc1 e v : K))
        = lsum G.verts (fun v => (ind v e.2 : K) * 1) - lsum G.verts (fun v => ind v e.1 * 1) := by
      rw [← lsum_sub]
      exact lsum_congr (fun v _ => by unfold inc1; grind)
    rw [this, h1, h2]; grind
  rw [h3]; grind

theorem Graph.reach_boundary (G : Graph) {r v : Nat} (h : G.Reach r v) :
    ImOn (bd1 (R := K) G.edges) (Supported G.edges) (fun u => ind u v - ind u r) := by
  have hI := imOn_isSub (bd1_isLin (K := K) G.edges) (supported_isSub G.edges)
  have one : ∀ e ∈ G.edges, ImOn (bd1 (R := K) G.edges) (Supported G.edges)
      (fun u => ind u e.2 - ind u e.1) := by
    intro e he
    refine ⟨fun f => ind f e, fun f hf => ind_ne (fun h => hf (h ▸ he)), ?_⟩
    funext u
    exact lsum_ind G.edges_nodup he (fun f => inc1 f u)
  induction h with
  | refl =>
    have e : (fun u => (ind u r - ind u r : K)) = fun _ => 0 := by funext u; grind
    rw [e]; exact hI.zero
  | fwd e _ he ih =>
    have := hI.add _ _ ih (one e he)
    have e2 : (fun u => (ind u e.2 - ind u r : K))
        = fun u => (ind u e.1 - ind u r) + (ind u e.2 - ind u e.1) := by funext u; grind
    rw [e2]; exact this
  | bwd e _ he ih =>
    have := hI.sub ih (one e he)
    have e2 : (fun u => (ind u e.1 - ind u r : K))
        = fun u => (ind u e.2 - ind u r) - (ind u e.2 - ind u e.1) := by funext u; grind
    rw [e2]; exact this

/-- **A connected complex has `β₀ = 1`**, over every field. -/
theorem Complex.betti0_connected (X : Complex) (h : X.toGraph.Connected) : X.betti0 K = 1 := by
  have hI := imOn_isSub (bd1_isLin (K := K) X.edges) (supported_isSub X.edges)
  obtain ⟨r, hr, hreach⟩ := h
  apply HasDim.qdim_eq hI
  refine ⟨Nat, [0], fun _ u => ind u r, ⟨by simp, ?_, ?_, ?_⟩, rfl⟩
  · intro _ _ u hu
    exact ind_ne (fun h => hu (h ▸ hr))
  · rintro x ⟨z, _, hz⟩ j hj
    have hj : j = 0 := by simpa using hj
    subst hj
    have h1 := lsum_bd1 X.toGraph z
    rw [hz] at h1
    have h2 : lsum X.verts (fun u => (ind u r : K) * x 0) = x 0 :=
      lsum_ind X.verts_nodup hr (fun _ => x 0)
    rw [← h2, ← h1]
    exact lsum_congr (fun u _ => by unfold lincomb; simp only [lsum_cons, lsum_nil]; grind)
  · intro z hz
    refine ⟨fun _ => lsum X.verts z, ?_⟩
    have h1 := hI.lincomb X.verts z (fun v u => ind u v - ind u r)
      (fun v hv => X.toGraph.reach_boundary (hreach v hv))
    have e : (fun u => z u - lincomb [0] (fun _ => lsum X.verts z) (fun _ u => ind u r) u)
        = lincomb X.verts z (fun v u => ind u v - ind u r) := by
      funext u
      unfold lincomb
      have a1 : lsum X.verts (fun v => z v * (ind u v - ind u r))
          = lsum X.verts (fun v => ind v u * z v) - lsum X.verts z * ind u r := by
        rw [← lsum_mul_right, ← lsum_sub]
        exact lsum_congr (fun v _ => by rw [ind_comm v u]; grind)
      have a2 : lsum X.verts (fun v => ind v u * z v) = z u := by
        by_cases hu : u ∈ X.verts
        · exact lsum_ind X.verts_nodup hu z
        · rw [hz u hu]
          exact lsum_eq_zero (fun v hv => by
            have : v ≠ u := fun h => hu (by rw [← h]; exact hv)
            rw [ind_ne this]; grind)
      rw [a1, a2]
      simp only [lsum_cons, lsum_nil]
      grind
    rw [e]; exact h1

/-- A complex with a vertex has `β₀ ≥ 1`, over every field. -/
theorem Complex.betti0_pos (X : Complex) (h : X.verts ≠ []) : 1 ≤ X.betti0 K := by
  have hI := imOn_isSub (bd1_isLin (K := K) X.edges) (supported_isSub X.edges)
  obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil _ h
  have hd := hasDim_qdim (Z := Supported (K := K) X.verts) hI X.verts (fun _ h => h)
  apply Classical.byContradiction
  intro hlt
  have h0 : X.betti0 K = 0 := by omega
  unfold Complex.betti0 at h0
  rw [h0] at hd
  obtain ⟨ι, J, v, hb, hJ⟩ := hd
  have hJ : J = [] := List.length_eq_zero_iff.1 hJ
  subst hJ
  obtain ⟨x, z, _, hz⟩ := hb.span (fun u => ind u r) (fun u hu => ind_ne (fun h => hu (h ▸ hr)))
  have h1 := lsum_bd1 X.toGraph z
  rw [hz] at h1
  have h2 : lsum X.verts (fun u => (ind u r : K) * 1) = 1 :=
    lsum_ind X.verts_nodup hr (fun _ => 1)
  have h3 : lsum X.verts (fun u => (ind u r : K) - lincomb [] x v u)
      = lsum X.verts (fun u => (ind u r : K) * 1) :=
    lsum_congr (fun u _ => by unfold lincomb; rw [lsum_nil]; grind)
  rw [h3, h2] at h1
  exact Field.zero_ne_one h1.symm

theorem Complex.betti3_eq_zero (X : Complex) (h : X.tets = []) : X.betti3 K = 0 := by
  have := X.count3 (K := K)
  rw [h] at this
  simp at this
  omega

/-- For a complex with tetrahedra absent, `χ = β₀ - β₁ + β₂`. -/
theorem Complex.euler_poincare_two (X : Complex) (h : X.tets = []) :
    X.chi = (X.betti0 K : Int) - X.betti1 K + X.betti2 K := by
  have h1 := X.euler_poincare (K := K)
  rw [X.betti3_eq_zero h] at h1
  omega

end Betti0

/-! ## Propagation of a 2-cycle across edges -/

section Propagate

variable {R : Type} [CommRing R]

theorem ClosedSurface.step_ideal (S : ClosedSurface) {I : R → Prop} (hI : IsIdeal I) {z : Tri → R}
    (hz : ∀ e, I (bd2 S.tris z e)) {t s : Tri} (ht : t ∈ S.tris) (hs : s ∈ S.tris) {e : Edge}
    (het : e ∈ triFaces t) (hes : e ∈ triFaces s) : I (z s - z t) ∨ I (z s + z t) := by
  by_cases hts : t = s
  · subst hts
    left
    have : z t - z t = 0 := by grind
    rw [this]; exact hI.zero
  · have h := hz e
    rw [S.bd2_at ht hs hts het hes] at h
    rcases inc2_unit (R := R) (S.tri_lt t ht) het with h1 | h1 <;>
      rcases inc2_unit (R := R) (S.tri_lt s hs) hes with h2 | h2 <;> rw [h1, h2] at h
    · right
      have : z s + z t = z t * 1 + z s * 1 := by grind
      rw [this]; exact h
    · left
      have : z s - z t = -1 * (z t * 1 + z s * -1) := by grind
      rw [this]; exact hI.smul _ _ h
    · left
      have : z s - z t = z t * -1 + z s * 1 := by grind
      rw [this]; exact h
    · right
      have : z s + z t = -1 * (z t * -1 + z s * -1) := by grind
      rw [this]; exact hI.smul _ _ h

/-- Up to sign and modulo an ideal, a cycle takes one value on linked triangles. -/
theorem ClosedSurface.linked_ideal (S : ClosedSurface) {I : R → Prop} (hI : IsIdeal I)
    {z : Tri → R} (hz : ∀ e, I (bd2 S.tris z e)) {t s : Tri}
    (h : Linked S.tris (fun _ => True) t s) : I (z s - z t) ∨ I (z s + z t) := by
  induction h with
  | refl =>
    left
    have : z t - z t = 0 := by grind
    rw [this]; exact hI.zero
  | @step a b e _ hs hr _ he1 he2 ih =>
    have neg : ∀ a, I a → I (-1 * a) := fun a h => hI.smul _ _ h
    rcases S.step_ideal hI hz hs hr he1 he2 with h1 | h1 <;> rcases ih with h2 | h2
    · left
      have : z b - z t = (z b - z a) + (z a - z t) := by grind
      rw [this]; exact hI.add _ _ h1 h2
    · right
      have : z b + z t = (z b - z a) + (z a + z t) := by grind
      rw [this]; exact hI.add _ _ h1 h2
    · right
      have : z b + z t = (z b + z a) + -1 * (z a - z t) := by grind
      rw [this]; exact hI.add _ _ h1 (neg _ h2)
    · left
      have : z b - z t = (z b + z a) + -1 * (z a + z t) := by grind
      rw [this]; exact hI.add _ _ h1 (neg _ h2)

theorem ClosedSurface.linked_vanish (S : ClosedSurface) {I : R → Prop} (hI : IsIdeal I)
    {z : Tri → R} (hz : ∀ e, I (bd2 S.tris z e)) {t s : Tri}
    (h : Linked S.tris (fun _ => True) t s) (h0 : I (z t)) : I (z s) := by
  rcases S.linked_ideal hI hz h with h1 | h1
  · have : z s = (z s - z t) + z t := by grind
    rw [this]; exact hI.add _ _ h1 h0
  · have : z s = (z s + z t) + -1 * z t := by grind
    rw [this]; exact hI.add _ _ h1 (hI.smul _ _ h0)

end Propagate

/-! ## Orientability -/

/-- **Orientable:** signs on the triangles whose integer boundary vanishes. -/
def ClosedSurface.Orientable (S : ClosedSurface) : Prop :=
  ∃ o : Tri → Int, (∀ t ∈ S.tris, o t = 1 ∨ o t = -1) ∧ ∀ e, bd2 S.tris o e = 0

/-- The integer boundary of a choice of signs has coefficients `0`, `2` and `-2`. -/
theorem ClosedSurface.bd2_signs (S : ClosedSurface) {o : Tri → Int}
    (ho : ∀ t ∈ S.tris, o t = 1 ∨ o t = -1) (e : Edge) :
    bd2 S.tris o e = 0 ∨ bd2 S.tris o e = 2 ∨ bd2 S.tris o e = -2 := by
  by_cases he : e ∈ S.edges
  · obtain ⟨t, s, ht, hs, hts, het, hes, _⟩ := S.two_tris he
    rw [S.bd2_at ht hs hts het hes]
    rcases ho t ht with h1 | h1 <;> rcases ho s hs with h2 | h2 <;>
      rcases inc2_unit (R := Int) (S.tri_lt t ht) het with h3 | h3 <;>
      rcases inc2_unit (R := Int) (S.tri_lt s hs) hes with h4 | h4 <;>
      rw [h1, h2, h3, h4] <;> decide
  · exact .inl (bd2_supported S.toComplex o e he)

/-- A chain that is a multiple `a * ±1` modulo an ideal not containing `2 a` yields an
orientation. -/
theorem ClosedSurface.orientable_of_ideal {R : Type} [CommRing R] (S : ClosedSurface)
    {I : R → Prop} (hI : IsIdeal I) {z : Tri → R} (hz : ∀ e, I (bd2 S.tris z e)) {t0 : Tri}
    (hc : ∀ s ∈ S.tris, Linked S.tris (fun _ => True) t0 s) (ha : ¬ I (z t0 + z t0)) :
    S.Orientable := by
  classical
  let o : Tri → Int := fun t => if I (z t - z t0) then 1 else -1
  have hsign : ∀ t ∈ S.tris, o t = 1 ∨ o t = -1 := by
    intro t _
    by_cases h : I (z t - z t0) <;> simp [o, h]
  refine ⟨o, hsign, fun e => ?_⟩
  have hzo : ∀ t ∈ S.tris, I (z t - z t0 * (o t : R)) := by
    intro t ht
    by_cases h : I (z t - z t0)
    · have h1 : o t = 1 := by simp [o, h]
      have : z t - z t0 * ((o t : Int) : R) = z t - z t0 := by
        rw [h1, Lean.Grind.Ring.intCast_one]; grind
      rw [this]; exact h
    · have h1 : o t = -1 := by simp [o, h]
      have : z t - z t0 * ((o t : Int) : R) = z t + z t0 := by
        rw [h1, Lean.Grind.Ring.intCast_neg, Lean.Grind.Ring.intCast_one]; grind
      rw [this]
      exact (S.linked_ideal hI hz (hc t ht)).resolve_left h
  have hsum : ∀ (L : List Tri) (f : Tri → R), (∀ t ∈ L, I (f t)) → I (lsum L f) := by
    intro L f h
    induction L with
    | nil => exact hI.zero
    | cons a t ih => exact hI.add _ _ (h a (by simp)) (ih (fun b hb => h b (by simp [hb])))
  have h1 : I (bd2 S.tris (fun t => z t - z t0 * (o t : R)) e) :=
    hsum _ _ (fun t ht => by
      have := hI.smul (inc2 t e) _ (hzo t ht)
      have e2 : (z t - z t0 * (o t : R)) * inc2 t e = inc2 t e * (z t - z t0 * (o t : R)) := by
        grind
      rw [e2]; exact this)
  rw [bd2_sub_smul, ← cast_bd2] at h1
  have h2 : I (z t0 * ((bd2 S.tris o e : Int) : R)) := by
    have : z t0 * ((bd2 S.tris o e : Int) : R)
        = bd2 S.tris z e + -1 * (bd2 S.tris z e - z t0 * ((bd2 S.tris o e : Int) : R)) := by grind
    rw [this]; exact hI.add _ _ (hz e) (hI.smul _ _ h1)
  have two : ((2 : Int) : R) = 1 + 1 := by
    have : (2 : Int) = 1 + 1 := rfl
    rw [this, Lean.Grind.Ring.intCast_add, Lean.Grind.Ring.intCast_one]
  rcases S.bd2_signs hsign e with h | h | h
  · exact h
  · exfalso; apply ha
    rw [h, two] at h2
    have : z t0 + z t0 = z t0 * (1 + 1) := by grind
    rw [this]; exact h2
  · exfalso; apply ha
    rw [h, Lean.Grind.Ring.intCast_neg, two] at h2
    have : z t0 + z t0 = -1 * (z t0 * -(1 + 1)) := by grind
    rw [this]; exact hI.smul _ _ h2

/-- **Orientable means a nonzero integer 2-cycle**, for a connected closed surface. -/
theorem ClosedSurface.orientable_iff (S : ClosedSurface) (hc : S.Connected) :
    S.Orientable ↔ ∃ z : Tri → Int, (∀ e, bd2 S.tris z e = 0) ∧ ∃ t ∈ S.tris, z t ≠ 0 := by
  obtain ⟨t0, ht0, hl, _⟩ := hc
  constructor
  · rintro ⟨o, ho, hz⟩
    refine ⟨o, hz, t0, ht0, ?_⟩
    rcases ho t0 ht0 with h | h <;> rw [h] <;> decide
  · rintro ⟨z, hz, t, ht, hne⟩
    refine S.orientable_of_ideal isIdeal_zero hz hl (fun h => hne ?_)
    exact S.linked_vanish isIdeal_zero hz (hl t ht) (by omega)

/-- **On a connected non-orientable closed surface every integer 2-cycle is zero.** -/
theorem ClosedSurface.cycle_eq_zero (S : ClosedSurface) (hc : S.Connected) (hn : ¬ S.Orientable)
    {z : Tri → Int} (hz : ∀ e, bd2 S.tris z e = 0) : ∀ t ∈ S.tris, z t = 0 := by
  intro t ht
  apply Classical.byContradiction
  intro h
  exact hn ((S.orientable_iff hc).2 ⟨z, hz, t, ht, h⟩)

/-- **The mod 2 fundamental class.** In every closed surface the sum of all triangles is a cycle
modulo 2. -/
theorem ClosedSurface.fundamental_class {R : Type} [CommRing R] (h2 : (1 : R) + 1 = 0)
    (S : ClosedSurface) (e : Edge) : bd2 S.tris (fun _ => (1 : R)) e = 0 := by
  by_cases he : e ∈ S.edges
  · obtain ⟨t, s, ht, hs, hts, het, hes, _⟩ := S.two_tris he
    rw [S.bd2_at ht hs hts het hes]
    rcases inc2_unit (R := R) (S.tri_lt t ht) het with h3 | h3 <;>
      rcases inc2_unit (R := R) (S.tri_lt s hs) hes with h4 | h4 <;> rw [h3, h4] <;> grind
  · exact bd2_supported S.toComplex _ e he

theorem ClosedSurface.fundamental_class_F2 (S : ClosedSurface) (e : Edge) :
    bd2 S.tris (fun _ => (1 : F2)) e = 0 := S.fundamental_class (by decide) e

/-! ## Betti numbers of connected closed surfaces over every field -/

section Classify

variable {K : Type} [Field K]

theorem imOn_nil_iff (S : ClosedSurface) (z : Tri → K) :
    ImOn (bd3 (R := K) S.tets) (Supported S.tets) z ↔ IsZero z := by
  rw [S.no_tets]
  constructor
  · rintro ⟨w, _, rfl⟩; intro t; rfl
  · intro h
    refine ⟨fun _ => 0, fun _ _ => rfl, ?_⟩
    funext t; rw [h t]; rfl

theorem ClosedSurface.betti2_one (S : ClosedSurface) (hc : S.Connected) (o : Tri → K)
    (ho : ∀ t ∈ S.tris, o t ≠ 0) (hz : ∀ e, bd2 S.tris o e = 0) : S.betti2 K = 1 := by
  obtain ⟨t0, ht0, hl, _⟩ := hc
  classical
  have hI := imOn_isSub (bd3_isLin (K := K) S.tets) (supported_isSub S.tets)
  apply HasDim.qdim_eq hI
  let w : Tri → K := fun t => if t ∈ S.tris then o t else 0
  have hw : ∀ t ∈ S.tris, w t = o t := fun t ht => by simp [w, ht]
  refine ⟨Nat, [0], fun _ => w, ⟨by simp, ?_, ?_, ?_⟩, rfl⟩
  · intro _ _
    refine ⟨fun t ht => by simp [w, ht], fun e => ?_⟩
    rw [bd2_congr hw]; exact hz e
  · intro x hx j hj
    have hj : j = 0 := by simpa using hj
    subst hj
    rw [imOn_nil_iff] at hx
    have h := hx t0
    unfold lincomb at h
    simp only [lsum_cons, lsum_nil, hw t0 ht0] at h
    have h1 := Field.mul_inv_cancel (ho t0 ht0)
    have : x 0 = (x 0 * o t0 + 0) * (o t0)⁻¹ := by grind
    rw [this, h]; grind
  · rintro z ⟨hzs, hzc⟩
    refine ⟨fun _ => z t0 * (o t0)⁻¹, ?_⟩
    rw [imOn_nil_iff]
    intro t
    show z t - lincomb [0] (fun _ => z t0 * (o t0)⁻¹) (fun _ => w) t = 0
    unfold lincomb
    simp only [lsum_cons, lsum_nil]
    by_cases ht : t ∈ S.tris
    · rw [hw t ht]
      have h1 := S.linked_vanish (I := fun a : K => a = 0) isIdeal_zero
        (z := fun t => z t - (z t0 * (o t0)⁻¹) * o t)
        (fun e => by
          show bd2 S.tris (fun t => z t - (z t0 * (o t0)⁻¹) * o t) e = 0
          rw [bd2_sub_smul, hzc e, hz e]; grind) (hl t ht)
        (by
          show z t0 - z t0 * (o t0)⁻¹ * o t0 = 0
          have := Field.mul_inv_cancel (ho t0 ht0)
          grind)
      have h1 : z t - z t0 * (o t0)⁻¹ * o t = 0 := h1
      grind
    · rw [hzs t ht]
      have : w t = 0 := by simp [w, ht]
      rw [this]; grind

theorem ClosedSurface.betti2_zero (S : ClosedSurface) (hc : S.Connected) (hn : ¬ S.Orientable)
    (h2 : (1 : K) + 1 ≠ 0) : S.betti2 K = 0 := by
  obtain ⟨t0, ht0, hl, _⟩ := hc
  have hI := imOn_isSub (bd3_isLin (K := K) S.tets) (supported_isSub S.tets)
  apply HasDim.qdim_eq hI
  refine ⟨Nat, [], fun _ _ => 0, ⟨by simp, by simp, by simp, ?_⟩, rfl⟩
  rintro z ⟨hzs, hzc⟩
  refine ⟨fun _ => 0, ?_⟩
  rw [imOn_nil_iff]
  intro t
  show z t - 0 = 0
  have h0 : z t0 = 0 := by
    apply Classical.byContradiction
    intro h
    apply hn
    refine S.orientable_of_ideal isIdeal_zero hzc hl (fun h' => h ?_)
    have h3 := Field.mul_inv_cancel h2
    have : z t0 = (z t0 + z t0) * ((1 : K) + 1)⁻¹ := by grind
    rw [this, h']; grind
  by_cases ht : t ∈ S.tris
  · have : z t = 0 := S.linked_vanish isIdeal_zero hzc (hl t ht) h0
    rw [this]; grind
  · rw [hzs t ht]; grind

/-- **Orientable case.** Over every field a connected orientable closed surface has Betti numbers
`(1, 2 - χ, 1)`. -/
theorem ClosedSurface.betti_orientable (S : ClosedSurface) (hc : S.Connected)
    (h : S.Orientable) :
    S.betti0 K = 1 ∧ (S.betti1 K : Int) = 2 - S.chi ∧ S.betti2 K = 1 ∧ S.betti3 K = 0 := by
  have h0 := S.toComplex.betti0_connected (K := K) (S.connected_graph hc)
  obtain ⟨o, ho, hz⟩ := h
  have h2 : S.betti2 K = 1 := by
    refine S.betti2_one hc (fun t => ((o t : Int) : K)) ?_ ?_
    · intro t ht h
      have k := Field.zero_ne_one (α := K)
      rcases ho t ht with h1 | h1
      · simp only [h1, Lean.Grind.Ring.intCast_one] at h
        exact k h.symm
      · simp only [h1, Lean.Grind.Ring.intCast_neg, Lean.Grind.Ring.intCast_one] at h
        apply k; grind
    · intro e
      rw [← cast_bd2, hz e, Lean.Grind.Ring.intCast_zero]
  have h3 := S.toComplex.betti3_eq_zero (K := K) S.no_tets
  have h4 := S.toComplex.euler_poincare_two (K := K) S.no_tets
  exact ⟨h0, by omega, h2, h3⟩

/-- **Characteristic two.** There every connected closed surface has Betti numbers
`(1, 2 - χ, 1)`, orientable or not. -/
theorem ClosedSurface.betti_char_two (S : ClosedSurface) (hc : S.Connected)
    (h2 : (1 : K) + 1 = 0) :
    S.betti0 K = 1 ∧ (S.betti1 K : Int) = 2 - S.chi ∧ S.betti2 K = 1 ∧ S.betti3 K = 0 := by
  have h0 := S.toComplex.betti0_connected (K := K) (S.connected_graph hc)
  have h2 : S.betti2 K = 1 := S.betti2_one hc (fun _ => 1)
    (fun _ _ h => Field.zero_ne_one h.symm) (S.fundamental_class h2)
  have h3 := S.toComplex.betti3_eq_zero (K := K) S.no_tets
  have h4 := S.toComplex.euler_poincare_two (K := K) S.no_tets
  exact ⟨h0, by omega, h2, h3⟩

/-- **Non-orientable case.** Over every field of characteristic other than two, a connected
non-orientable closed surface has Betti numbers `(1, 1 - χ, 0)`. -/
theorem ClosedSurface.betti_nonorientable (S : ClosedSurface) (hc : S.Connected)
    (h : ¬ S.Orientable) (h2 : (1 : K) + 1 ≠ 0) :
    S.betti0 K = 1 ∧ (S.betti1 K : Int) = 1 - S.chi ∧ S.betti2 K = 0 ∧ S.betti3 K = 0 := by
  have h0 := S.toComplex.betti0_connected (K := K) (S.connected_graph hc)
  have h2 := S.betti2_zero (K := K) hc h h2
  have h3 := S.toComplex.betti3_eq_zero (K := K) S.no_tets
  have h4 := S.toComplex.euler_poincare_two (K := K) S.no_tets
  exact ⟨h0, by omega, h2, h3⟩

end Classify

/-! ## Torsion in the first integer homology group -/

/-- An integer 1-cycle of the complex. -/
def Complex.IsCycle1 (X : Complex) (w : Edge → Int) : Prop :=
  (∀ e, e ∉ X.edges → w e = 0) ∧ ∀ v, bd1 X.edges w v = 0

/-- An integer 1-chain that bounds. -/
def Complex.IsBoundary1 (X : Complex) (w : Edge → Int) : Prop :=
  ∃ c : Tri → Int, ∀ e, bd2 X.tris c e = w e

/-- Half of the boundary of the sum of all triangles. -/
def halfBoundary (X : Complex) (e : Edge) : Int := bd2 X.tris (fun _ => (1 : Int)) e / 2

theorem ClosedSurface.two_half (S : ClosedSurface) (e : Edge) :
    2 * halfBoundary S.toComplex e = bd2 S.tris (fun _ => (1 : Int)) e := by
  unfold halfBoundary
  rcases S.bd2_signs (o := fun _ => 1) (fun _ _ => .inl rfl) e with h | h | h <;> rw [h] <;> decide

theorem ClosedSurface.half_cycle (S : ClosedSurface) : S.IsCycle1 (halfBoundary S.toComplex) := by
  constructor
  · intro e he
    unfold halfBoundary
    rw [bd2_supported S.toComplex _ e he]; rfl
  · intro v
    have h1 : bd1 S.edges (fun e => 2 * halfBoundary S.toComplex e) v = 0 := by
      have : (fun e => 2 * halfBoundary S.toComplex e) = bd2 S.tris (fun _ => (1 : Int)) :=
        funext S.two_half
      rw [this]; exact S.bd1_bd2_int _ v
    rw [bd1_smul] at h1
    omega

/-- **Torsion of order two.** On a non-orientable closed surface half the boundary of the sum of
all triangles is a cycle that does not bound, while its double bounds. No connectedness is
needed. -/
theorem ClosedSurface.half_torsion (S : ClosedSurface) (hn : ¬ S.Orientable) :
    S.IsCycle1 (halfBoundary S.toComplex) ∧ ¬ S.IsBoundary1 (halfBoundary S.toComplex) ∧
      S.IsBoundary1 (fun e => 2 * halfBoundary S.toComplex e) := by
  refine ⟨S.half_cycle, ?_, ⟨fun _ => 1, fun e => (S.two_half e).symm⟩⟩
  rintro ⟨c, hc⟩
  -- `1 - 2 c` is an integer cycle with odd coefficients; its residue modulo 4 orients `S`
  apply hn
  let z : Tri → Int := fun t => 1 - 2 * c t
  have hz : ∀ e, bd2 S.tris z e = 0 := by
    intro e
    show bd2 S.tris (fun t => 1 - 2 * c t) e = 0
    rw [bd2_sub_smul, ← S.two_half, hc e]; omega
  let o : Tri → Int := fun t => if z t % 4 = 1 then 1 else -1
  have ho : ∀ t ∈ S.tris, o t = 1 ∨ o t = -1 := by
    intro t _; by_cases h : z t % 4 = 1 <;> simp [o, h]
  have hzo : ∀ t, ∃ q, z t = o t + 4 * q := by
    intro t
    by_cases h : z t % 4 = 1
    · exact ⟨z t / 4, by simp only [o, h, ↓reduceIte]; omega⟩
    · refine ⟨(z t + 1) / 4, ?_⟩
      have h1 : z t = 1 - 2 * c t := rfl
      simp only [o, h, ↓reduceIte]; omega
  obtain ⟨q, hq⟩ := Classical.axiomOfChoice hzo
  refine ⟨o, ho, fun e => ?_⟩
  have h1 : bd2 S.tris z e = bd2 S.tris o e + 4 * bd2 S.tris q e := by
    have e1 : z = fun t => o t - (-4) * q t := by funext t; rw [hq t]; omega
    rw [e1, bd2_sub_smul]; omega
  rw [hz e] at h1
  rcases S.bd2_signs ho e with h | h | h <;> omega

/-- **The torsion is exactly `Z/2`.** On a connected non-orientable closed surface, a cycle with a
bounding nonzero multiple bounds, or differs from the half boundary by a boundary. -/
theorem ClosedSurface.torsion_exact (S : ClosedSurface) (hc : S.Connected) (hn : ¬ S.Orientable)
    {w : Edge → Int} {n : Int} (hn0 : n ≠ 0) (h : S.IsBoundary1 (fun e => n * w e)) :
    S.IsBoundary1 w ∨ S.IsBoundary1 (fun e => w e - halfBoundary S.toComplex e) := by
  obtain ⟨t0, ht0, hl, _⟩ := hc
  obtain ⟨c, hcw⟩ := h
  have hcw : ∀ e, bd2 S.tris c e = n * w e := hcw
  have hI := isIdeal_dvd n
  have hz : ∀ e, n ∣ bd2 S.tris c e := fun e => ⟨w e, hcw e⟩
  have h2 : n ∣ c t0 + c t0 := Classical.byContradiction (fun h =>
    hn (S.orientable_of_ideal hI hz hl h))
  have hall : ∀ t ∈ S.tris, n ∣ c t - c t0 := by
    intro t ht
    rcases S.linked_ideal hI hz (hl t ht) with h | h
    · exact h
    · have : c t - c t0 = (c t + c t0) + -1 * (c t0 + c t0) := by omega
      rw [this]; exact Int.dvd_add h (Int.dvd_mul_of_dvd_right h2)
  obtain ⟨k, hk⟩ := h2
  -- a representative `a` of `c t0` with `2 a = 0` or `2 a = n`
  have hrep : ∃ a : Int, n ∣ c t0 - a ∧ (a = 0 ∨ a + a = n) := by
    rcases Int.emod_two_eq k with hk2 | hk2
    · refine ⟨0, ⟨k / 2, ?_⟩, .inl rfl⟩
      have : k = 2 * (k / 2) := by omega
      rw [this] at hk
      have e : n * (2 * (k / 2)) = 2 * (n * (k / 2)) := by grind
      omega
    · refine ⟨c t0 - n * (k / 2), ⟨k / 2, by omega⟩, .inr ?_⟩
      have : k = 2 * (k / 2) + 1 := by omega
      rw [this] at hk
      have e : n * (2 * (k / 2) + 1) = 2 * (n * (k / 2)) + n := by grind
      omega
  obtain ⟨a, ha, ha2⟩ := hrep
  have hq : ∀ t, ∃ q, t ∈ S.tris → c t = a + n * q := by
    intro t
    by_cases ht : t ∈ S.tris
    · obtain ⟨x, hx⟩ := hall t ht
      obtain ⟨y, hy⟩ := ha
      refine ⟨x + y, fun _ => ?_⟩
      have : n * (x + y) = n * x + n * y := by grind
      omega
    · exact ⟨0, fun h => absurd h ht⟩
  obtain ⟨q, hq⟩ := Classical.axiomOfChoice hq
  have hb : ∀ e, n * w e = a * (2 * halfBoundary S.toComplex e) + n * bd2 S.tris q e := by
    intro e
    rw [← hcw e, S.two_half]
    have h1 : bd2 S.tris c e = bd2 S.tris (fun t => a * 1 - (-n) * q t) e :=
      bd2_congr (fun t ht => by rw [hq t ht]; grind) e
    rw [h1, bd2_sub_smul, bd2_smul]; grind
  rcases ha2 with rfl | ha2
  · refine .inl ⟨q, fun e => ?_⟩
    have := hb e
    exact (Int.eq_of_mul_eq_mul_left hn0 (by rw [this]; omega)).symm
  · refine .inr ⟨q, fun e => ?_⟩
    have := hb e
    apply Int.eq_of_mul_eq_mul_left hn0
    have e1 : a * (2 * halfBoundary S.toComplex e) = (a + a) * halfBoundary S.toComplex e := by
      grind
    rw [ha2] at e1
    rw [Int.mul_sub]
    omega

/-- **No torsion in the orientable case.** On a connected orientable closed surface a cycle with a
bounding nonzero multiple bounds. -/
theorem ClosedSurface.torsion_free (S : ClosedSurface) (hc : S.Connected) (ho : S.Orientable)
    {w : Edge → Int} {n : Int} (hn0 : n ≠ 0) (h : S.IsBoundary1 (fun e => n * w e)) :
    S.IsBoundary1 w := by
  obtain ⟨t0, ht0, hl, _⟩ := hc
  obtain ⟨c, hcw⟩ := h
  have hcw : ∀ e, bd2 S.tris c e = n * w e := hcw
  obtain ⟨o, hos, hoz⟩ := ho
  let k : Int := o t0 * c t0
  have hz : ∀ e, bd2 S.tris (fun t => c t - k * o t) e = n * w e := by
    intro e; rw [bd2_sub_smul, hoz e, hcw e]; omega
  have h0 : n ∣ c t0 - k * o t0 := by
    have : c t0 - k * o t0 = 0 := by
      simp only [k]
      rcases hos t0 ht0 with h | h <;> rw [h] <;> omega
    rw [this]; exact Int.dvd_zero n
  have hall : ∀ t, ∃ q, t ∈ S.tris → c t - k * o t = n * q := by
    intro t
    by_cases ht : t ∈ S.tris
    · obtain ⟨q, hq⟩ := S.linked_vanish (isIdeal_dvd n) (z := fun t => c t - k * o t)
        (fun e => ⟨w e, hz e⟩) (hl t ht) h0
      exact ⟨q, fun _ => hq⟩
    · exact ⟨0, fun h => absurd h ht⟩
  obtain ⟨q, hq⟩ := Classical.axiomOfChoice hall
  refine ⟨q, fun e => ?_⟩
  apply Int.eq_of_mul_eq_mul_left hn0
  rw [← hz e, ← bd2_smul]
  exact bd2_congr (fun t ht => (hq t ht).symm) e

/-- The first integer homology group of a connected closed surface has 2-torsion exactly in the
non-orientable case. -/
theorem ClosedSurface.torsion_iff (S : ClosedSurface) (hc : S.Connected) :
    (∃ w, S.IsCycle1 w ∧ ¬ S.IsBoundary1 w ∧ S.IsBoundary1 (fun e => 2 * w e)) ↔
      ¬ S.Orientable := by
  constructor
  · rintro ⟨w, _, h1, h2⟩ ho
    exact h1 (S.torsion_free hc ho (by decide) h2)
  · intro hn
    exact ⟨_, S.half_torsion hn⟩

end SimplicialTopology
