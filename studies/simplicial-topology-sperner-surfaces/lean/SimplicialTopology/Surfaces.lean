import SimplicialTopology.SurfaceChecks
import SimplicialTopology.Moves

/-!
# Sphere, torus, projective plane and Klein bottle

Five explicit triangulations. Their Betti numbers over every field, their
orientability and their torsion follow from the general theorems, so the
kernel only checks finite combinatorial facts about the lists below.
-/

namespace SimplicialTopology

open Lean.Grind (Field)

/-! ## The triangulations -/

/-- The boundary of the tetrahedron, face counts `(4, 6, 4)`. -/
def sphere4 : ClosedSurface where
  verts := [0, 1, 2, 3]
  edges :=
    [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
  tris :=
    [(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)]
  tets := []
  verts_nodup := by decide +kernel
  edges_nodup := by decide +kernel
  edge_lt := by decide +kernel
  edge_left := by decide +kernel
  edge_right := by decide +kernel
  tris_nodup := by decide +kernel
  tets_nodup := by decide +kernel
  tri_lt := by decide +kernel
  tet_lt := by decide +kernel
  tri_faces := by decide +kernel
  tet_faces := by decide +kernel
  no_tets := rfl
  two := by decide +kernel

/-- The boundary of the octahedron, face counts `(6, 12, 8)`. -/
def sphere6 : ClosedSurface where
  verts := [0, 1, 2, 3, 4, 5]
  edges :=
    [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 5), (2, 4), (2, 5), (3, 4), (3, 5),
    (4, 5)]
  tris :=
    [(0, 1, 2), (0, 1, 3), (0, 2, 4), (0, 3, 4), (1, 2, 5), (1, 3, 5), (2, 4, 5), (3, 4, 5)]
  tets := []
  verts_nodup := by decide +kernel
  edges_nodup := by decide +kernel
  edge_lt := by decide +kernel
  edge_left := by decide +kernel
  edge_right := by decide +kernel
  tris_nodup := by decide +kernel
  tets_nodup := by decide +kernel
  tri_lt := by decide +kernel
  tet_lt := by decide +kernel
  tri_faces := by decide +kernel
  tet_faces := by decide +kernel
  no_tets := rfl
  two := by decide +kernel

/-- The 7-vertex torus of Möbius and Császár, face counts `(7, 21, 14)`. Its triangles are
`{i, i+1, i+3}` and `{i, i+2, i+3}` modulo 7. -/
def torus7 : ClosedSurface where
  verts := [0, 1, 2, 3, 4, 5, 6]
  edges :=
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6),
    (2, 3), (2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)]
  tris :=
    [(0, 1, 3), (0, 1, 5), (0, 2, 3), (0, 2, 6), (0, 4, 5), (0, 4, 6), (1, 2, 4), (1, 2, 6),
    (1, 3, 4), (1, 5, 6), (2, 3, 5), (2, 4, 5), (3, 4, 6), (3, 5, 6)]
  tets := []
  verts_nodup := by decide +kernel
  edges_nodup := by decide +kernel
  edge_lt := by decide +kernel
  edge_left := by decide +kernel
  edge_right := by decide +kernel
  tris_nodup := by decide +kernel
  tets_nodup := by decide +kernel
  tri_lt := by decide +kernel
  tet_lt := by decide +kernel
  tri_faces := by decide +kernel
  tet_faces := by decide +kernel
  no_tets := rfl
  two := by decide +kernel

/-- The 6-vertex projective plane, the icosahedron modulo its antipodal map, face counts
`(6, 15, 10)`. -/
def proj6 : ClosedSurface where
  verts := [0, 1, 2, 3, 4, 5]
  edges :=
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4),
    (2, 5), (3, 4), (3, 5), (4, 5)]
  tris :=
    [(0, 1, 2), (0, 1, 3), (0, 2, 4), (0, 3, 5), (0, 4, 5), (1, 2, 5), (1, 3, 4), (1, 4, 5),
    (2, 3, 4), (2, 3, 5)]
  tets := []
  verts_nodup := by decide +kernel
  edges_nodup := by decide +kernel
  edge_lt := by decide +kernel
  edge_left := by decide +kernel
  edge_right := by decide +kernel
  tris_nodup := by decide +kernel
  tets_nodup := by decide +kernel
  tri_lt := by decide +kernel
  tet_lt := by decide +kernel
  tri_faces := by decide +kernel
  tet_faces := by decide +kernel
  no_tets := rfl
  two := by decide +kernel

/-- An 8-vertex Klein bottle, face counts `(8, 24, 16)`. -/
def klein8 : ClosedSurface where
  verts := [0, 1, 2, 3, 4, 5, 6, 7]
  edges :=
    [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (1, 3), (1, 4), (1, 5), (1, 7),
    (2, 3), (2, 4), (2, 5), (2, 6), (3, 4), (3, 5), (3, 6), (3, 7), (4, 5), (4, 6), (4, 7),
    (5, 6), (6, 7)]
  tris :=
    [(0, 1, 3), (0, 1, 5), (0, 2, 5), (0, 2, 6), (0, 3, 4), (0, 4, 7), (0, 6, 7), (1, 3, 7),
    (1, 4, 5), (1, 4, 7), (2, 3, 4), (2, 3, 5), (2, 4, 6), (3, 5, 6), (3, 6, 7), (4, 5, 6)]
  tets := []
  verts_nodup := by decide +kernel
  edges_nodup := by decide +kernel
  edge_lt := by decide +kernel
  edge_left := by decide +kernel
  edge_right := by decide +kernel
  tris_nodup := by decide +kernel
  tets_nodup := by decide +kernel
  tri_lt := by decide +kernel
  tet_lt := by decide +kernel
  tri_faces := by decide +kernel
  tet_faces := by decide +kernel
  no_tets := rfl
  two := by decide +kernel

/-! ## Connectedness, manifold points and orientability -/

theorem sphere4_connected : sphere4.Connected := connectedB_sound _ (by decide +kernel)
theorem sphere4_manifold : sphere4.IsManifold := ringB_sound _ (by decide +kernel)

theorem sphere6_connected : sphere6.Connected := connectedB_sound _ (by decide +kernel)
theorem sphere6_manifold : sphere6.IsManifold := ringB_sound _ (by decide +kernel)

theorem torus7_connected : torus7.Connected := connectedB_sound _ (by decide +kernel)
theorem torus7_manifold : torus7.IsManifold := ringB_sound _ (by decide +kernel)

theorem proj6_connected : proj6.Connected := connectedB_sound _ (by decide +kernel)
theorem proj6_manifold : proj6.IsManifold := ringB_sound _ (by decide +kernel)

theorem klein8_connected : klein8.Connected := connectedB_sound _ (by decide +kernel)
theorem klein8_manifold : klein8.IsManifold := ringB_sound _ (by decide +kernel)

/-- Explicit signs whose integer boundary vanishes. -/
theorem sphere4_orientable : sphere4.Orientable :=
  orientB_sound _ (o := signOf sphere4.tris [1, -1, 1, -1]) (by decide +kernel)

/-- Explicit signs whose integer boundary vanishes. -/
theorem sphere6_orientable : sphere6.Orientable :=
  orientB_sound _ (o := signOf sphere6.tris [1, -1, 1, -1, -1, 1, -1, 1]) (by decide +kernel)

/-- Explicit signs whose integer boundary vanishes. -/
theorem torus7_orientable : torus7.Orientable :=
  orientB_sound _ (o := signOf torus7.tris [1, -1, -1, 1, 1, -1, 1, -1, -1, 1, 1, -1, 1, -1]) (by decide +kernel)

/-- A closed walk of triangles that comes back with the opposite orientation. -/
theorem proj6_not_orientable : ¬ proj6.Orientable :=
  reversingB_sound _ (w :=
    [(0, 1, 2), (0, 1, 3), (0, 3, 5), (2, 3, 5), (1, 2, 5), (0, 1, 2)]) (by decide +kernel)

/-- A closed walk of triangles that comes back with the opposite orientation. -/
theorem klein8_not_orientable : ¬ klein8.Orientable :=
  reversingB_sound _ (w :=
    [(0, 1, 3), (0, 3, 4), (0, 4, 7), (1, 4, 7), (1, 3, 7), (0, 1, 3)]) (by decide +kernel)

/-! ## Face counts and Euler characteristics -/

/-- The numbers of vertices, edges and triangles. -/
def ClosedSurface.fvec (S : ClosedSurface) : Nat × Nat × Nat :=
  (S.verts.length, S.edges.length, S.tris.length)

theorem fvec_table : sphere4.fvec = (4, 6, 4) ∧ sphere6.fvec = (6, 12, 8) ∧
    torus7.fvec = (7, 21, 14) ∧ proj6.fvec = (6, 15, 10) ∧ klein8.fvec = (8, 24, 16) := by
  decide +kernel

theorem chi_table : sphere4.chi = 2 ∧ sphere6.chi = 2 ∧ torus7.chi = 0 ∧ proj6.chi = 1 ∧
    klein8.chi = 0 := by decide +kernel

/-- The edges of the torus, the projective plane and the tetrahedron are all pairs of vertices:
their edge graphs are the complete graphs on 7, 6 and 4 vertices. -/
theorem complete_skeleta :
    (∀ a ∈ torus7.verts, ∀ b ∈ torus7.verts, ¬ a < b ∨ (a, b) ∈ torus7.edges) ∧
    (∀ a ∈ proj6.verts, ∀ b ∈ proj6.verts, ¬ a < b ∨ (a, b) ∈ proj6.edges) ∧
    (∀ a ∈ sphere4.verts, ∀ b ∈ sphere4.verts, ¬ a < b ∨ (a, b) ∈ sphere4.edges) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The rotation `i ↦ i + 1` modulo 7 permutes the triangles of the torus, so all its vertices
look alike. -/
theorem torus7_rotation :
    ∀ t ∈ torus7.tris, mkT ((t.1 + 1) % 7) ((t.2.1 + 1) % 7) ((t.2.2 + 1) % 7) ∈ torus7.tris := by
  decide +kernel

/-! ## Betti numbers -/

/-- The four Betti numbers over a field. -/
noncomputable def Complex.betti (X : Complex) (K : Type) [Field K] : Nat × Nat × Nat × Nat :=
  (X.betti0 K, X.betti1 K, X.betti2 K, X.betti3 K)

theorem betti_eq {X : Complex} {K : Type} [Field K] {a b c : Nat} {d : Int}
    (h : X.betti0 K = a ∧ (X.betti1 K : Int) = d - X.chi ∧ X.betti2 K = c ∧ X.betti3 K = 0)
    (hb : d - X.chi = b) : X.betti K = (a, b, c, 0) := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  have h1 : X.betti1 K = b := by omega
  unfold Complex.betti
  rw [h0, h1, h2, h3]

theorem sphere4_betti (K : Type) [Field K] : sphere4.betti K = (1, 0, 1, 0) :=
  betti_eq (sphere4.betti_orientable sphere4_connected sphere4_orientable) (by decide +kernel)

theorem sphere6_betti (K : Type) [Field K] : sphere6.betti K = (1, 0, 1, 0) :=
  betti_eq (sphere6.betti_orientable sphere6_connected sphere6_orientable) (by decide +kernel)

theorem torus7_betti (K : Type) [Field K] : torus7.betti K = (1, 2, 1, 0) :=
  betti_eq (torus7.betti_orientable torus7_connected torus7_orientable) (by decide +kernel)

theorem F2_char_two : (1 : F2) + 1 = 0 := by decide

theorem Rat_char_ne_two : (1 : Rat) + 1 ≠ 0 := by decide +kernel

theorem proj6_betti_F2 : proj6.betti F2 = (1, 1, 1, 0) :=
  betti_eq (proj6.betti_char_two proj6_connected F2_char_two) (by decide +kernel)

theorem proj6_betti_Rat : proj6.betti Rat = (1, 0, 0, 0) :=
  betti_eq (proj6.betti_nonorientable proj6_connected proj6_not_orientable Rat_char_ne_two)
    (by decide +kernel)

theorem klein8_betti_F2 : klein8.betti F2 = (1, 2, 1, 0) :=
  betti_eq (klein8.betti_char_two klein8_connected F2_char_two) (by decide +kernel)

theorem klein8_betti_Rat : klein8.betti Rat = (1, 1, 0, 0) :=
  betti_eq (klein8.betti_nonorientable klein8_connected klein8_not_orientable Rat_char_ne_two)
    (by decide +kernel)

/-! ## Integer 2-cycles and torsion -/

/-- `ker ∂₂ = 0` over the integers for the projective plane and the Klein bottle. -/
theorem integer_cycles_vanish :
    (∀ z : Tri → Int, (∀ e, bd2 proj6.tris z e = 0) → ∀ t ∈ proj6.tris, z t = 0) ∧
    (∀ z : Tri → Int, (∀ e, bd2 klein8.tris z e = 0) → ∀ t ∈ klein8.tris, z t = 0) :=
  ⟨fun _ => proj6.cycle_eq_zero proj6_connected proj6_not_orientable,
    fun _ => klein8.cycle_eq_zero klein8_connected klein8_not_orientable⟩

/-- `H₁` has torsion exactly `Z/2`: some cycle `z` does not bound while `2 z` does, and every
cycle with a bounding nonzero multiple is homologous to `0` or to `z`. -/
def ClosedSurface.TorsionZ2 (S : ClosedSurface) : Prop :=
  ∃ z, S.IsCycle1 z ∧ ¬ S.IsBoundary1 z ∧ S.IsBoundary1 (fun e => 2 * z e) ∧
    ∀ w, ∀ n : Int, n ≠ 0 → S.IsBoundary1 (fun e => n * w e) →
      S.IsBoundary1 w ∨ S.IsBoundary1 (fun e => w e - z e)

/-- `H₁` has no torsion: a cycle with a bounding nonzero multiple bounds. -/
def ClosedSurface.TorsionFree (S : ClosedSurface) : Prop :=
  ∀ w, ∀ n : Int, n ≠ 0 → S.IsBoundary1 (fun e => n * w e) → S.IsBoundary1 w

theorem ClosedSurface.torsionZ2 (S : ClosedSurface) (hc : S.Connected) (hn : ¬ S.Orientable) :
    S.TorsionZ2 := by
  obtain ⟨h1, h2, h3⟩ := S.half_torsion hn
  exact ⟨_, h1, h2, h3, fun _ _ hn0 h => S.torsion_exact hc hn hn0 h⟩

theorem ClosedSurface.TorsionZ2.not_free {S : ClosedSurface} (h : S.TorsionZ2) :
    ¬ S.TorsionFree := by
  obtain ⟨z, _, h2, h3, _⟩ := h
  exact fun hf => h2 (hf z 2 (by decide) h3)

theorem torsion_table : sphere4.TorsionFree ∧ sphere6.TorsionFree ∧ torus7.TorsionFree ∧
    proj6.TorsionZ2 ∧ klein8.TorsionZ2 :=
  ⟨fun _ _ => sphere4.torsion_free sphere4_connected sphere4_orientable,
    fun _ _ => sphere6.torsion_free sphere6_connected sphere6_orientable,
    fun _ _ => torus7.torsion_free torus7_connected torus7_orientable,
    proj6.torsionZ2 proj6_connected proj6_not_orientable,
    klein8.torsionZ2 klein8_connected klein8_not_orientable⟩

/-! ## Separation -/

/-- **What mod 2 invariants miss.** Torus and Klein bottle have the same Euler characteristic and
the same Betti numbers over every field of characteristic two. -/
theorem torus_klein_same_mod_two (K : Type) [Field K] (h : (1 : K) + 1 = 0) :
    torus7.chi = klein8.chi ∧ torus7.betti K = klein8.betti K := by
  refine ⟨by decide +kernel, ?_⟩
  rw [torus7_betti]
  exact (betti_eq (klein8.betti_char_two klein8_connected h) (by decide +kernel)).symm

/-- **What the integers see.** The two surfaces differ in orientability, in rational Betti
numbers, and in torsion. -/
theorem torus_klein_separated :
    (torus7.Orientable ∧ ¬ klein8.Orientable) ∧ torus7.betti Rat ≠ klein8.betti Rat ∧
      (torus7.TorsionFree ∧ ¬ klein8.TorsionFree) := by
  refine ⟨⟨torus7_orientable, klein8_not_orientable⟩, ?_, torsion_table.2.2.1,
    torsion_table.2.2.2.2.not_free⟩
  rw [torus7_betti, klein8_betti_Rat]; decide

/-- **Pairwise separation.** The rational Betti numbers of sphere, torus, projective plane and
Klein bottle are pairwise different. -/
theorem rational_betti_separate :
    [sphere4.betti Rat, torus7.betti Rat, proj6.betti Rat, klein8.betti Rat].Nodup := by
  rw [sphere4_betti, torus7_betti, proj6_betti_Rat, klein8_betti_Rat]; decide

/-- Euler characteristic and mod 2 Betti numbers take only three values on the four surfaces. -/
theorem mod_two_betti_table :
    sphere4.betti F2 = (1, 0, 1, 0) ∧ torus7.betti F2 = (1, 2, 1, 0) ∧
      proj6.betti F2 = (1, 1, 1, 0) ∧ klein8.betti F2 = (1, 2, 1, 0) :=
  ⟨sphere4_betti F2, torus7_betti F2, proj6_betti_F2, klein8_betti_F2⟩

/-- Euler characteristic together with orientability separates the four surfaces. -/
theorem chi_orientable_separate (S T : ClosedSurface)
    (hS : S ∈ [sphere4, torus7, proj6, klein8]) (hT : T ∈ [sphere4, torus7, proj6, klein8])
    (h1 : S.chi = T.chi) (h2 : S.Orientable ↔ T.Orientable) : S = T := by
  obtain ⟨c1, _, c2, c3, c4⟩ := chi_table
  have a := torus7_orientable
  have b := klein8_not_orientable
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hS hT
  rcases hS with rfl | rfl | rfl | rfl <;> rcases hT with rfl | rfl | rfl | rfl <;>
    first
      | rfl
      | exact absurd h1 (by simp only [c1, c2, c3, c4]; decide)
      | exact absurd (h2.1 a) b
      | exact absurd (h2.2 a) b

/-! ## Why connectedness matters -/

/-- A sphere and a separate projective plane, taken as one closed surface. -/
def twoParts : ClosedSurface where
  verts := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
  edges :=
    [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (4, 5), (4, 6), (4, 7), (4, 8), (4, 9),
    (5, 6), (5, 7), (5, 8), (5, 9), (6, 7), (6, 8), (6, 9), (7, 8), (7, 9), (8, 9)]
  tris :=
    [(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3), (4, 5, 6), (4, 5, 7), (4, 6, 8), (4, 7, 9),
    (4, 8, 9), (5, 6, 9), (5, 7, 8), (5, 8, 9), (6, 7, 8), (6, 7, 9)]
  tets := []
  verts_nodup := by decide +kernel
  edges_nodup := by decide +kernel
  edge_lt := by decide +kernel
  edge_left := by decide +kernel
  edge_right := by decide +kernel
  tris_nodup := by decide +kernel
  tets_nodup := by decide +kernel
  tri_lt := by decide +kernel
  tet_lt := by decide +kernel
  tri_faces := by decide +kernel
  tet_faces := by decide +kernel
  no_tets := rfl
  two := by decide +kernel

/-- **A nonzero integer 2-cycle does not orient a disconnected surface.** The equivalence in
`ClosedSurface.orientable_iff` needs the connectedness it assumes. -/
theorem cycle_without_orientation :
    (∃ z : Tri → Int, (∀ e, bd2 twoParts.tris z e = 0) ∧ ∃ t ∈ twoParts.tris, z t ≠ 0) ∧
      ¬ twoParts.Orientable := by
  refine ⟨⟨signOf twoParts.tris [1, -1, 1, -1], fun e => ?_, (0, 1, 2), by decide +kernel,
    by decide +kernel⟩, reversingB_sound _ (w :=
      [(4, 5, 6), (4, 5, 7), (4, 7, 9), (6, 7, 9), (5, 6, 9), (4, 5, 6)]) (by decide +kernel)⟩
  by_cases he : e ∈ twoParts.edges
  · revert e; decide +kernel
  · exact bd2_supported twoParts.toComplex _ e he

/-- The torus and the projective plane have the fewest vertices possible for their Euler
characteristic. -/
theorem minimal_vertices :
    (∀ S : ClosedSurface, S.chi = torus7.chi → S.verts ≠ [] → torus7.verts.length ≤ S.verts.length) ∧
    (∀ S : ClosedSurface, S.chi = proj6.chi → S.tris ≠ [] → proj6.verts.length ≤ S.verts.length) := by
  obtain ⟨_, _, c2, c3, _⟩ := chi_table
  constructor
  · intro S h h0
    exact S.seven_vertices (by rw [h, c2]; decide) h0
  · intro S h h0
    exact S.six_vertices (by rw [h, c3]; decide) h0

end SimplicialTopology
