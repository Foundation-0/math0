import SimplicialTopology.LinearAlgebra

/-!
# Simplicial complexes of dimension at most three

Simplices are strictly increasing tuples of natural numbers. A complex is given
by duplicate-free lists of vertices, edges, triangles and tetrahedra that are
closed under taking faces. The oriented boundary maps are defined over every
commutative ring at once, so the integer and the mod 2 statements are instances
of the same theorems.
-/

namespace SimplicialTopology

open Lean.Grind (CommRing Field)

abbrev Edge := Nat × Nat
abbrev Tri := Nat × Nat × Nat
abbrev Tet := Nat × Nat × Nat × Nat

/-- The field with two elements. -/
abbrev F2 := Fin 2

instance : Inv F2 := ⟨id⟩

instance : HPow F2 Int F2 := ⟨fun a n => if n = 0 then 1 else a⟩

theorem F2.cases (a : F2) : a = 0 ∨ a = 1 := by revert a; decide

instance : Field F2 where
  div_eq_mul_inv := by decide
  zero_ne_one := by decide
  inv_zero := rfl
  mul_inv_cancel := by decide
  zpow_zero := by decide
  zpow_succ := by
    intro a n
    show (if (n : Int) + 1 = 0 then (1 : F2) else a) = (if (n : Int) = 0 then 1 else a) * a
    rw [ite_eq_right (by omega)]
    revert a
    by_cases h : (n : Int) = 0
    · simp only [eq_true h, ↓reduceIte]; decide
    · simp only [eq_false h, ↓reduceIte]; decide
  zpow_neg := by
    intro a n
    show (if -n = 0 then (1 : F2) else a) = id (if n = 0 then 1 else a)
    by_cases h : n = 0
    · subst h; rfl
    · rw [ite_eq_right (by omega), ite_eq_right h]; rfl

/-! ## Faces and signed incidence -/

/-- The three edges of a triangle. -/
def triFaces (t : Tri) : List Edge := [(t.2.1, t.2.2), (t.1, t.2.2), (t.1, t.2.1)]

/-- The four triangles of a tetrahedron. -/
def tetFaces (t : Tet) : List Tri :=
  [(t.2.1, t.2.2.1, t.2.2.2), (t.1, t.2.2.1, t.2.2.2), (t.1, t.2.1, t.2.2.2), (t.1, t.2.1, t.2.2.1)]

section Boundary

variable {R : Type} [CommRing R]

/-- Signed incidence of an edge and a vertex: `[b] - [a]` for the edge `(a, b)`. -/
def inc1 (e : Edge) (v : Nat) : R := ind v e.2 - ind v e.1

/-- Signed incidence of a triangle and an edge: `(b,c) - (a,c) + (a,b)`. -/
def inc2 (t : Tri) (e : Edge) : R :=
  ind e (t.2.1, t.2.2) - ind e (t.1, t.2.2) + ind e (t.1, t.2.1)

/-- Signed incidence of a tetrahedron and a triangle: `(b,c,d) - (a,c,d) + (a,b,d) - (a,b,c)`. -/
def inc3 (t : Tet) (f : Tri) : R :=
  ind f (t.2.1, t.2.2.1, t.2.2.2) - ind f (t.1, t.2.2.1, t.2.2.2)
    + ind f (t.1, t.2.1, t.2.2.2) - ind f (t.1, t.2.1, t.2.2.1)

/-- The boundary of a chain of edges. -/
def bd1 (es : List Edge) (z : Edge → R) (v : Nat) : R := lsum es (fun e => z e * inc1 e v)

/-- The boundary of a chain of triangles. -/
def bd2 (ts : List Tri) (z : Tri → R) (e : Edge) : R := lsum ts (fun t => z t * inc2 t e)

/-- The boundary of a chain of tetrahedra. -/
def bd3 (qs : List Tet) (z : Tet → R) (f : Tri) : R := lsum qs (fun q => z q * inc3 q f)

theorem lsum_inc2_mul {es : List Edge} (hes : es.Nodup) {t : Tri}
    (ht : ∀ e ∈ triFaces t, e ∈ es) (g : Edge → R) :
    lsum es (fun e => inc2 t e * g e) = g (t.2.1, t.2.2) - g (t.1, t.2.2) + g (t.1, t.2.1) := by
  rw [← lsum_ind hes (ht (t.2.1, t.2.2) (by simp [triFaces])) g,
    ← lsum_ind hes (ht (t.1, t.2.2) (by simp [triFaces])) g,
    ← lsum_ind hes (ht (t.1, t.2.1) (by simp [triFaces])) g, ← lsum_sub, ← lsum_add]
  apply lsum_congr
  intro e _
  unfold inc2
  grind

theorem lsum_inc3_mul {ts : List Tri} (hts : ts.Nodup) {q : Tet}
    (hq : ∀ t ∈ tetFaces q, t ∈ ts) (g : Tri → R) :
    lsum ts (fun t => inc3 q t * g t)
      = g (q.2.1, q.2.2.1, q.2.2.2) - g (q.1, q.2.2.1, q.2.2.2)
        + g (q.1, q.2.1, q.2.2.2) - g (q.1, q.2.1, q.2.2.1) := by
  rw [← lsum_ind hts (hq (q.2.1, q.2.2.1, q.2.2.2) (by simp [tetFaces])) g,
    ← lsum_ind hts (hq (q.1, q.2.2.1, q.2.2.2) (by simp [tetFaces])) g,
    ← lsum_ind hts (hq (q.1, q.2.1, q.2.2.2) (by simp [tetFaces])) g,
    ← lsum_ind hts (hq (q.1, q.2.1, q.2.2.1) (by simp [tetFaces])) g,
    ← lsum_sub, ← lsum_add, ← lsum_sub]
  apply lsum_congr
  intro e _
  unfold inc3
  grind

/-- **`∂₁ ∘ ∂₂ = 0`** over every commutative ring. -/
theorem bd1_bd2 {es : List Edge} (hes : es.Nodup) {ts : List Tri}
    (h : ∀ t ∈ ts, ∀ e ∈ triFaces t, e ∈ es) (z : Tri → R) (v : Nat) :
    bd1 es (bd2 ts z) v = 0 := by
  unfold bd1 bd2
  have : lsum es (fun e => lsum ts (fun t => z t * inc2 t e) * inc1 e v)
      = lsum ts (fun t => z t * lsum es (fun e => inc2 t e * (inc1 e v : R))) := by
    simp only [← lsum_mul_right, ← lsum_mul_left]
    rw [lsum_comm]
    apply lsum_congr; intro t _
    apply lsum_congr; intro e _
    grind
  rw [this]
  apply lsum_eq_zero
  intro t ht
  rw [lsum_inc2_mul hes (h t ht)]
  unfold inc1
  grind

/-- **`∂₂ ∘ ∂₃ = 0`** over every commutative ring. -/
theorem bd2_bd3 {ts : List Tri} (hts : ts.Nodup) {qs : List Tet}
    (h : ∀ q ∈ qs, ∀ t ∈ tetFaces q, t ∈ ts) (z : Tet → R) (e : Edge) :
    bd2 ts (bd3 qs z) e = 0 := by
  unfold bd2 bd3
  have : lsum ts (fun t => lsum qs (fun q => z q * inc3 q t) * inc2 t e)
      = lsum qs (fun q => z q * lsum ts (fun t => inc3 q t * (inc2 t e : R))) := by
    simp only [← lsum_mul_right, ← lsum_mul_left]
    rw [lsum_comm]
    apply lsum_congr; intro t _
    apply lsum_congr; intro e _
    grind
  rw [this]
  apply lsum_eq_zero
  intro q hq
  rw [lsum_inc3_mul hts (h q hq)]
  unfold inc2
  grind

end Boundary

/-! ## Reduction modulo two -/

attribute [local instance] Lean.Grind.Ring.intCast

theorem cast_lsum {S : Type} [CommRing S] {ι : Type} (L : List ι) (f : ι → Int) :
    ((lsum L f : Int) : S) = lsum L (fun a => ((f a : Int) : S)) := by
  induction L with
  | nil => exact Lean.Grind.Ring.intCast_zero
  | cons a t ih => rw [lsum_cons, lsum_cons, Lean.Grind.Ring.intCast_add, ih]

theorem cast_ind {S : Type} [CommRing S] {ι : Type} [DecidableEq ι] (a b : ι) :
    ((ind a b : Int) : S) = ind a b := by
  unfold ind
  split
  · exact Lean.Grind.Ring.intCast_one
  · exact Lean.Grind.Ring.intCast_zero

theorem cast_inc1 {S : Type} [CommRing S] (e : Edge) (v : Nat) :
    ((inc1 e v : Int) : S) = inc1 e v := by
  unfold inc1
  rw [Lean.Grind.Ring.intCast_sub, cast_ind, cast_ind]

theorem cast_inc2 {S : Type} [CommRing S] (t : Tri) (e : Edge) :
    ((inc2 t e : Int) : S) = inc2 t e := by
  unfold inc2
  rw [Lean.Grind.Ring.intCast_add, Lean.Grind.Ring.intCast_sub, cast_ind, cast_ind, cast_ind]

theorem cast_inc3 {S : Type} [CommRing S] (q : Tet) (t : Tri) :
    ((inc3 q t : Int) : S) = inc3 q t := by
  unfold inc3
  rw [Lean.Grind.Ring.intCast_sub, Lean.Grind.Ring.intCast_add, Lean.Grind.Ring.intCast_sub,
    cast_ind, cast_ind, cast_ind, cast_ind]

/-- Reducing coefficients commutes with `∂₁`; with `S = F2` this is reduction mod 2. -/
theorem cast_bd1 {S : Type} [CommRing S] (es : List Edge) (z : Edge → Int) (v : Nat) :
    ((bd1 es z v : Int) : S) = bd1 es (fun e => (z e : S)) v := by
  unfold bd1
  rw [cast_lsum]
  apply lsum_congr; intro e _
  rw [Lean.Grind.Ring.intCast_mul, cast_inc1]

/-- Reducing coefficients commutes with `∂₂`. -/
theorem cast_bd2 {S : Type} [CommRing S] (ts : List Tri) (z : Tri → Int) (e : Edge) :
    ((bd2 ts z e : Int) : S) = bd2 ts (fun t => (z t : S)) e := by
  unfold bd2
  rw [cast_lsum]
  apply lsum_congr; intro t _
  rw [Lean.Grind.Ring.intCast_mul, cast_inc2]

/-- Reducing coefficients commutes with `∂₃`. -/
theorem cast_bd3 {S : Type} [CommRing S] (qs : List Tet) (z : Tet → Int) (t : Tri) :
    ((bd3 qs z t : Int) : S) = bd3 qs (fun q => (z q : S)) t := by
  unfold bd3
  rw [cast_lsum]
  apply lsum_congr; intro q _
  rw [Lean.Grind.Ring.intCast_mul, cast_inc3]

/-- Over the two-element field the signs disappear: an edge meets its two endpoints. -/
theorem inc1_F2 (e : Edge) (h : e.1 < e.2) (v : Nat) :
    (inc1 e v : F2) = if v = e.1 ∨ v = e.2 then 1 else 0 := by
  unfold inc1 ind
  by_cases h1 : v = e.1 <;> by_cases h2 : v = e.2 <;> simp [h1, h2] <;> grind

/-- Over the two-element field the signs disappear: a triangle meets its three edges. -/
theorem inc2_F2 (t : Tri) (h : t.1 < t.2.1 ∧ t.2.1 < t.2.2) (e : Edge) :
    (inc2 t e : F2) = if e ∈ triFaces t then 1 else 0 := by
  obtain ⟨a, b, c⟩ := t
  obtain ⟨x, y⟩ := e
  simp only [inc2, ind, triFaces, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at *
  by_cases h1 : x = b ∧ y = c <;> by_cases h2 : x = a ∧ y = c <;> by_cases h3 : x = a ∧ y = b <;>
    simp [h1, h2, h3] <;> grind

/-! ## Graphs and complexes -/

/-- A finite simple graph: an abstract simplicial complex of dimension at most one. -/
structure Graph where
  verts : List Nat
  edges : List Edge
  verts_nodup : verts.Nodup
  edges_nodup : edges.Nodup
  edge_lt : ∀ e ∈ edges, e.1 < e.2
  edge_left : ∀ e ∈ edges, e.1 ∈ verts
  edge_right : ∀ e ∈ edges, e.2 ∈ verts

/-- A finite abstract simplicial complex of dimension at most three. Every simplex is an
increasing tuple, no simplex is repeated, and every face of a simplex is present. -/
structure Complex extends Graph where
  tris : List Tri
  tets : List Tet
  tris_nodup : tris.Nodup
  tets_nodup : tets.Nodup
  tri_lt : ∀ t ∈ tris, t.1 < t.2.1 ∧ t.2.1 < t.2.2
  tet_lt : ∀ q ∈ tets, q.1 < q.2.1 ∧ q.2.1 < q.2.2.1 ∧ q.2.2.1 < q.2.2.2
  tri_faces : ∀ t ∈ tris, ∀ e ∈ triFaces t, e ∈ edges
  tet_faces : ∀ q ∈ tets, ∀ t ∈ tetFaces q, t ∈ tris

/-- A graph seen as a complex without triangles. -/
def Graph.toComplex (G : Graph) : Complex where
  toGraph := G
  tris := []
  tets := []
  tris_nodup := by simp
  tets_nodup := by simp
  tri_lt := by simp
  tet_lt := by simp
  tri_faces := by simp
  tet_faces := by simp

/-- **`∂₁ ∘ ∂₂ = 0` over the integers**, for every finite complex. -/
theorem Complex.bd1_bd2_int (X : Complex) (z : Tri → Int) (v : Nat) :
    bd1 X.edges (bd2 X.tris z) v = 0 := bd1_bd2 X.edges_nodup X.tri_faces z v

/-- **`∂₂ ∘ ∂₃ = 0` over the integers**, for every finite complex. -/
theorem Complex.bd2_bd3_int (X : Complex) (z : Tet → Int) (e : Edge) :
    bd2 X.tris (bd3 X.tets z) e = 0 := bd2_bd3 X.tris_nodup X.tet_faces z e

/-- **`∂₁ ∘ ∂₂ = 0` modulo 2**, for every finite complex. -/
theorem Complex.bd1_bd2_F2 (X : Complex) (z : Tri → F2) (v : Nat) :
    bd1 X.edges (bd2 X.tris z) v = 0 := bd1_bd2 X.edges_nodup X.tri_faces z v

/-- **`∂₂ ∘ ∂₃ = 0` modulo 2**, for every finite complex. -/
theorem Complex.bd2_bd3_F2 (X : Complex) (z : Tet → F2) (e : Edge) :
    bd2 X.tris (bd3 X.tets z) e = 0 := bd2_bd3 X.tris_nodup X.tet_faces z e

/-! ## Linearity and supports -/

section Linear

variable {K : Type} [Field K]

theorem sumMap_isLin {σ τ : Type} (L : List σ) (c : σ → τ → K) :
    IsLin (fun (z : σ → K) (t : τ) => lsum L (fun s => z s * c s t)) where
  add := by
    intro u v; funext t
    rw [← lsum_add]
    apply lsum_congr; intro s _; grind
  smul := by
    intro a u; funext t
    rw [← lsum_mul_left]
    apply lsum_congr; intro s _; grind

theorem bd1_isLin (es : List Edge) : IsLin (bd1 (R := K) es) := sumMap_isLin es inc1
theorem bd2_isLin (ts : List Tri) : IsLin (bd2 (R := K) ts) := sumMap_isLin ts inc2
theorem bd3_isLin (qs : List Tet) : IsLin (bd3 (R := K) qs) := sumMap_isLin qs inc3

end Linear

theorem bd1_supported {R : Type} [CommRing R] (G : Graph) (z : Edge → R) (v : Nat)
    (hv : v ∉ G.verts) : bd1 G.edges z v = 0 := by
  apply lsum_eq_zero
  intro e he
  unfold inc1
  rw [ind_ne (fun h => hv (by rw [h]; exact G.edge_right e he)),
    ind_ne (fun h => hv (by rw [h]; exact G.edge_left e he))]
  grind

theorem inc2_eq_zero {R : Type} [CommRing R] {t : Tri} {e : Edge} (h : e ∉ triFaces t) :
    (inc2 t e : R) = 0 := by
  simp only [triFaces, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  unfold inc2
  rw [ind_ne h.1, ind_ne h.2.1, ind_ne h.2.2]; grind

theorem inc3_eq_zero {R : Type} [CommRing R] {q : Tet} {t : Tri} (h : t ∉ tetFaces q) :
    (inc3 q t : R) = 0 := by
  simp only [tetFaces, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  unfold inc3
  rw [ind_ne h.1, ind_ne h.2.1, ind_ne h.2.2.1, ind_ne h.2.2.2]; grind

theorem bd2_supported {R : Type} [CommRing R] (X : Complex) (z : Tri → R) (e : Edge)
    (he : e ∉ X.edges) : bd2 X.tris z e = 0 := by
  apply lsum_eq_zero
  intro t ht
  rw [inc2_eq_zero (fun h => he (X.tri_faces t ht e h))]; grind

theorem bd3_supported {R : Type} [CommRing R] (X : Complex) (z : Tet → R) (t : Tri)
    (ht : t ∉ X.tris) : bd3 X.tets z t = 0 := by
  apply lsum_eq_zero
  intro q hq
  rw [inc3_eq_zero (fun h => ht (X.tet_faces q hq t h))]; grind

/-! ## Betti numbers and the Euler-Poincaré formula -/

/-- The Euler characteristic `f₀ - f₁ + f₂ - f₃`. -/
def Complex.chi (X : Complex) : Int :=
  X.verts.length - X.edges.length + X.tris.length - X.tets.length

section Betti

variable (K : Type) [Field K]

/-- `H₀` is the quotient of all 0-chains by boundaries of 1-chains. -/
noncomputable def Complex.betti0 (X : Complex) : Nat :=
  qdim (ImOn (bd1 (R := K) X.edges) (Supported X.edges)) (Supported X.verts)

/-- `H₁` is the quotient of 1-cycles by boundaries of 2-chains. -/
noncomputable def Complex.betti1 (X : Complex) : Nat :=
  qdim (ImOn (bd2 (R := K) X.tris) (Supported X.tris))
    (KerOn (bd1 (R := K) X.edges) (Supported X.edges))

/-- `H₂` is the quotient of 2-cycles by boundaries of 3-chains. -/
noncomputable def Complex.betti2 (X : Complex) : Nat :=
  qdim (ImOn (bd3 (R := K) X.tets) (Supported X.tets))
    (KerOn (bd2 (R := K) X.tris) (Supported X.tris))

/-- `H₃` is the space of 3-cycles. -/
noncomputable def Complex.betti3 (X : Complex) : Nat :=
  qdim IsZero (KerOn (bd3 (R := K) X.tets) (Supported X.tets))

/-- The rank of a linear map restricted to chains on `L`. -/
noncomputable def rankOn {σ τ : Type} (T : (σ → K) → (τ → K)) (L : List σ) : Nat :=
  qdim IsZero (ImOn T (Supported L))

end Betti

section EulerPoincare

variable {K : Type} [Field K]

/-- One step of the Euler-Poincaré count: `f = β + rank(in) + rank(out)`. -/
theorem homology_count {ρ σ τ : Type} [DecidableEq σ] {S : (ρ → K) → (σ → K)}
    {T : (σ → K) → (τ → K)} (hS : IsLin S) (hT : IsLin T) (M : List ρ) (L : List σ) (N : List τ)
    (hL : L.Nodup) (hSL : ∀ z, Supported L (S z)) (hTN : ∀ z, Supported N (T z))
    (hTS : ∀ z, Supported M z → IsZero (T (S z))) :
    rankOn K S M + qdim (ImOn S (Supported M)) (KerOn T (Supported L)) + rankOn K T L
      = L.length := by
  have hsubM := supported_isSub (K := K) M
  have hsubL := supported_isSub (K := K) L
  have hI := imOn_isSub hS hsubM
  have hk := kerOn_isSub hT hsubL
  have h1 : HasDim IsZero (ImOn S (Supported M)) (rankOn K S M) :=
    hasDim_qdim isZero_isSub L (by rintro _ ⟨z, _, rfl⟩; exact hSL z)
  have h2 := hasDim_qdim (Z := KerOn T (Supported L)) hI L (fun z h => h.1)
  have h3 : HasDim IsZero (ImOn T (Supported L)) (rankOn K T L) :=
    hasDim_qdim isZero_isSub N (by rintro _ ⟨z, _, rfl⟩; exact hTN z)
  have h4 : HasDim IsZero (KerOn T (Supported L)) _ := HasDim.add hI
    (fun z hz => by rw [funext hz]; exact hI.zero)
    (by rintro _ ⟨z, hz, rfl⟩; exact ⟨hSL z, hTS z hz⟩) h1 h2
  exact rank_nullity hT L hsubL (fun z h => h) h4 h3 (hasDim_supported hL)

theorem rankOn_nil {σ τ : Type} {T : (σ → K) → (τ → K)} (hT : IsLin T) : rankOn K T [] = 0 := by
  apply HasDim.qdim_eq isZero_isSub
  refine ⟨Nat, [], fun _ _ => 0, ⟨by simp, by simp, by simp, ?_⟩, rfl⟩
  rintro _ ⟨z, hz, rfl⟩
  refine ⟨fun _ => 0, fun t => ?_⟩
  have : z = fun _ => 0 := funext (fun s => hz s (by simp))
  rw [this, hT.zero]
  show (0 : K) - 0 = 0
  grind

theorem Complex.count0 (X : Complex) :
    X.betti0 K + rankOn K (bd1 X.edges) X.edges = X.verts.length := by
  have hd := hasDim_qdim (K := K) (Z := Supported X.verts)
    (imOn_isSub (bd1_isLin X.edges) (supported_isSub X.edges)) X.verts (fun _ h => h)
  have hI := imOn_isSub (bd1_isLin (K := K) X.edges) (supported_isSub X.edges)
  have h1 : HasDim IsZero (ImOn (bd1 (R := K) X.edges) (Supported X.edges)) _ :=
    hasDim_qdim isZero_isSub X.verts
      (by rintro _ ⟨z, _, rfl⟩; exact fun v hv => bd1_supported X.toGraph z v hv)
  have := (HasDim.add hI (fun z hz => by rw [funext hz]; exact hI.zero)
    (by rintro _ ⟨z, _, rfl⟩; exact fun v hv => bd1_supported X.toGraph z v hv) h1 hd).unique
      isZero_isSub (hasDim_supported X.verts_nodup)
  unfold Complex.betti0 rankOn
  omega

theorem Complex.count1 (X : Complex) :
    rankOn K (bd2 X.tris) X.tris + X.betti1 K + rankOn K (bd1 X.edges) X.edges
      = X.edges.length :=
  homology_count (bd2_isLin _) (bd1_isLin _) X.tris X.edges X.verts X.edges_nodup
    (fun z e he => bd2_supported X z e he) (fun z v hv => bd1_supported X.toGraph z v hv)
    (fun z _ v => bd1_bd2 X.edges_nodup X.tri_faces z v)

theorem Complex.count2 (X : Complex) :
    rankOn K (bd3 X.tets) X.tets + X.betti2 K + rankOn K (bd2 X.tris) X.tris
      = X.tris.length :=
  homology_count (bd3_isLin _) (bd2_isLin _) X.tets X.tris X.edges X.tris_nodup
    (fun z e he => bd3_supported X z e he) (fun z v hv => bd2_supported X z v hv)
    (fun z _ v => bd2_bd3 X.tris_nodup X.tet_faces z v)

theorem Complex.count3 (X : Complex) :
    X.betti3 K + rankOn K (bd3 X.tets) X.tets = X.tets.length := by
  have hS := supported_isSub (K := K) X.tets
  have h1 := hasDim_qdim (K := K) (Z := KerOn (bd3 X.tets) (Supported X.tets)) isZero_isSub
    X.tets (fun _ h => h.1)
  have h2 : HasDim IsZero (ImOn (bd3 (R := K) X.tets) (Supported X.tets)) _ :=
    hasDim_qdim isZero_isSub X.tris
      (by rintro _ ⟨z, _, rfl⟩; exact fun v hv => bd3_supported X z v hv)
  exact rank_nullity (bd3_isLin X.tets) X.tets hS (fun _ h => h) h1 h2
    (hasDim_supported X.tets_nodup)

/-- **Euler-Poincaré theorem.** For every finite complex and every field of coefficients,
`f₀ - f₁ + f₂ - f₃ = β₀ - β₁ + β₂ - β₃`. -/
theorem Complex.euler_poincare (X : Complex) :
    X.chi = (X.betti0 K : Int) - X.betti1 K + X.betti2 K - X.betti3 K := by
  have h0 := X.count0 (K := K)
  have h1 := X.count1 (K := K)
  have h2 := X.count2 (K := K)
  have h3 := X.count3 (K := K)
  unfold Complex.chi
  omega

/-- Euler-Poincaré with coefficients in the field with two elements. -/
theorem Complex.euler_poincare_F2 (X : Complex) :
    X.chi = (X.betti0 F2 : Int) - X.betti1 F2 + X.betti2 F2 - X.betti3 F2 := X.euler_poincare

/-- Euler-Poincaré with rational coefficients. -/
theorem Complex.euler_poincare_Rat (X : Complex) :
    X.chi = (X.betti0 Rat : Int) - X.betti1 Rat + X.betti2 Rat - X.betti3 Rat := X.euler_poincare

/-- The alternating Betti sum does not depend on the field. -/
theorem Complex.betti_sum_field_independent (X : Complex) {K' : Type} [Field K'] :
    (X.betti0 K : Int) - X.betti1 K + X.betti2 K - X.betti3 K
      = (X.betti0 K' : Int) - X.betti1 K' + X.betti2 K' - X.betti3 K' := by
  rw [← X.euler_poincare, ← X.euler_poincare]

end EulerPoincare

/-! ## Euler-Poincaré in every dimension -/

/-- A finite chain complex over `K` with a finite list of cells in each degree. -/
structure CellComplex (K : Type) [Field K] where
  cell : Nat → Type
  dec : ∀ k, DecidableEq (cell k)
  cells : ∀ k, List (cell k)
  nodup : ∀ k, (cells k).Nodup
  bd : ∀ k, (cell (k + 1) → K) → (cell k → K)
  lin : ∀ k, IsLin (bd k)
  supp : ∀ k z, Supported (cells k) (bd k z)
  bd_bd : ∀ k z, IsZero (bd k (bd (k + 1) z))

section General

variable {K : Type} [Field K]

/-- The rank of the boundary map leaving degree `k` (zero in degree zero). -/
noncomputable def CellComplex.rk (C : CellComplex K) : Nat → Nat
  | 0 => 0
  | k + 1 => rankOn K (C.bd k) (C.cells (k + 1))

/-- Betti numbers of a finite chain complex: cycles modulo boundaries. -/
noncomputable def CellComplex.betti (C : CellComplex K) : Nat → Nat
  | 0 => qdim (ImOn (C.bd 0) (Supported (C.cells 1))) (Supported (C.cells 0))
  | k + 1 => qdim (ImOn (C.bd (k + 1)) (Supported (C.cells (k + 2))))
      (KerOn (C.bd k) (Supported (C.cells (k + 1))))

/-- Alternating sum `a 0 - a 1 + a 2 - ...` of the first `n` terms. -/
def altSum (a : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => altSum a n + (-1) ^ n * a n

theorem CellComplex.count (C : CellComplex K) (k : Nat) :
    (C.cells k).length = C.betti k + C.rk k + C.rk (k + 1) := by
  have := C.dec k
  cases k with
  | zero =>
    have hI := imOn_isSub (C.lin 0) (supported_isSub (C.cells 1))
    have hb : ∀ z, ImOn (C.bd 0) (Supported (C.cells 1)) z → Supported (C.cells 0) z := by
      rintro _ ⟨z, _, rfl⟩; exact C.supp 0 z
    have h1 := hasDim_qdim isZero_isSub (C.cells 0) hb
    have h2 := hasDim_qdim (Z := Supported (C.cells 0)) hI (C.cells 0) (fun _ h => h)
    have := (HasDim.add hI (fun z hz => by rw [funext hz]; exact hI.zero) hb h1 h2).unique
      isZero_isSub (hasDim_supported (C.nodup 0))
    show _ = qdim (ImOn (C.bd 0) (Supported (C.cells 1))) (Supported (C.cells 0)) + 0
      + qdim IsZero (ImOn (C.bd 0) (Supported (C.cells 1)))
    omega
  | succ k =>
    have := homology_count (C.lin (k + 1)) (C.lin k) (C.cells (k + 2)) (C.cells (k + 1))
      (C.cells k) (C.nodup (k + 1)) (C.supp (k + 1)) (C.supp k) (fun z _ => C.bd_bd k z)
    show _ = qdim (ImOn (C.bd (k + 1)) (Supported (C.cells (k + 2))))
      (KerOn (C.bd k) (Supported (C.cells (k + 1)))) + rankOn K (C.bd k) (C.cells (k + 1))
      + rankOn K (C.bd (k + 1)) (C.cells (k + 2))
    omega

/-- **Euler-Poincaré in every dimension:** if there are no cells in degree `n`, the alternating
sums of cell numbers and of Betti numbers below degree `n` agree. -/
theorem CellComplex.euler_poincare (C : CellComplex K) (n : Nat) (hn : C.cells n = []) :
    altSum (fun k => ((C.cells k).length : Int)) n = altSum (fun k => (C.betti k : Int)) n := by
  have key : ∀ m, altSum (fun k => ((C.cells k).length : Int)) m
      = altSum (fun k => (C.betti k : Int)) m - (-1) ^ m * (C.rk m : Int) := by
    intro m
    induction m with
    | zero => simp [altSum, CellComplex.rk]
    | succ m ih =>
      have := C.count m
      simp only [altSum, ih, this, Int.pow_succ]
      grind
  have h0 : C.rk n = 0 := by
    cases n with
    | zero => rfl
    | succ k =>
      show rankOn K (C.bd k) (C.cells (k + 1)) = 0
      rw [hn]; exact rankOn_nil (C.lin k)
  rw [key n, h0]; simp

end General

end SimplicialTopology
