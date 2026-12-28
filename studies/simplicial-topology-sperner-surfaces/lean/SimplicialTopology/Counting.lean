import SimplicialTopology.ChainComplex

/-!
# Double counting over the edges and triangles of a complex

Sums of natural numbers over lists, and the identity behind every incidence
count in this package: summing a weight over the edges of each triangle equals
summing it over all edges, each taken as often as triangles contain it.
-/

namespace SimplicialTopology

variable {ι κ : Type}

/-- Sum of a natural-number weight over a list. -/
def nsum : List ι → (ι → Nat) → Nat
  | [], _ => 0
  | a :: t, f => f a + nsum t f

theorem nsum_nil (f : ι → Nat) : nsum [] f = 0 := rfl

theorem nsum_cons (a : ι) (t : List ι) (f : ι → Nat) : nsum (a :: t) f = f a + nsum t f := rfl

theorem nsum_append (L M : List ι) (f : ι → Nat) : nsum (L ++ M) f = nsum L f + nsum M f := by
  induction L with
  | nil => simp [nsum_nil]
  | cons a t ih => simp only [List.cons_append, nsum_cons, ih]; omega

theorem nsum_congr {L : List ι} {f g : ι → Nat} (h : ∀ a ∈ L, f a = g a) : nsum L f = nsum L g := by
  induction L with
  | nil => rfl
  | cons a t ih => rw [nsum_cons, nsum_cons, h a (by simp), ih (fun b hb => h b (by simp [hb]))]

theorem nsum_add (L : List ι) (f g : ι → Nat) :
    nsum L (fun a => f a + g a) = nsum L f + nsum L g := by
  induction L with
  | nil => rfl
  | cons a t ih => simp only [nsum_cons, ih]; omega

theorem nsum_const (L : List ι) (k : Nat) : nsum L (fun _ => k) = k * L.length := by
  induction L with
  | nil => rfl
  | cons a t ih => rw [nsum_cons, ih, List.length_cons, Nat.mul_add]; omega

theorem nsum_le {L : List ι} {f g : ι → Nat} (h : ∀ a ∈ L, f a ≤ g a) : nsum L f ≤ nsum L g := by
  induction L with
  | nil => exact Nat.le_refl _
  | cons a t ih =>
    have h1 := h a (by simp)
    have h2 := ih (fun b hb => h b (by simp [hb]))
    simp only [nsum_cons]; omega

theorem nsum_comm (L : List ι) (M : List κ) (f : ι → κ → Nat) :
    nsum L (fun a => nsum M (f a)) = nsum M (fun b => nsum L (fun a => f a b)) := by
  induction L with
  | nil =>
    have : nsum M (fun b => nsum [] (fun a => f a b)) = 0 * M.length := nsum_const M 0
    rw [this, Nat.zero_mul]; rfl
  | cons a t ih => simp only [nsum_cons, ih, nsum_add]

theorem nsum_map (L : List κ) (g : κ → ι) (f : ι → Nat) :
    nsum (L.map g) f = nsum L (fun a => f (g a)) := by
  induction L with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, nsum_cons, ih]

theorem nsum_perm {L M : List ι} (h : L.Perm M) (f : ι → Nat) : nsum L f = nsum M f := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp only [nsum_cons, ih]
  | swap a b t => simp only [nsum_cons]; omega
  | trans _ _ h1 h2 => rw [h1, h2]

theorem nsum_filter (L : List ι) (p : ι → Bool) (f : ι → Nat) :
    nsum (L.filter p) f = nsum L (fun a => if p a then f a else 0) := by
  induction L with
  | nil => rfl
  | cons a t ih => by_cases h : p a <;> simp [h, nsum_cons, ih]

theorem countP_eq_nsum (L : List ι) (p : ι → Bool) :
    L.countP p = nsum L (fun a => if p a then 1 else 0) := by
  induction L with
  | nil => rfl
  | cons a t ih => by_cases h : p a <;> simp [h, nsum_cons, ih]; omega

theorem nsum_mul_ite (L : List ι) (p : ι → Bool) (k : Nat) :
    nsum L (fun a => if p a then k else 0) = k * L.countP p := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    by_cases h : p a
    · simp only [nsum_cons, ih, h, ↓reduceIte, List.countP_cons_of_pos, Nat.mul_add]; omega
    · simp [h, nsum_cons, ih]

theorem nsum_mod_congr {L : List ι} {f g : ι → Nat} {m : Nat} (h : ∀ a ∈ L, f a % m = g a % m) :
    nsum L f % m = nsum L g % m := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    have h1 := h a (by simp)
    have h2 := ih (fun b hb => h b (by simp [hb]))
    simp only [nsum_cons]
    rw [Nat.add_mod, h1, h2, ← Nat.add_mod]

theorem countP_unique {L : List ι} (hL : L.Nodup) {p : ι → Bool} {b : ι} (hb : b ∈ L)
    (h : ∀ a ∈ L, p a = true ↔ a = b) : L.countP p = 1 := by
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hb
  rw [List.nodup_append] at hL
  have hp : p b = true := (h b hb).2 rfl
  have h1 : A.countP p = 0 := List.countP_eq_zero.2 (fun a ha hpa => by
    have := (h a (by simp [ha])).1 hpa
    exact hL.2.2 a ha b (by simp) this)
  have h2 : B.countP p = 0 := List.countP_eq_zero.2 (fun a ha hpa => by
    have := (h a (by simp [ha])).1 hpa
    exact (List.nodup_cons.1 hL.2.1).1 (this ▸ ha))
  rw [List.countP_append, List.countP_cons_of_pos hp, h1, h2]

/-- How many triangles of the list contain the edge `e`. -/
def triCount (ts : List Tri) (e : Edge) : Nat := ts.countP (fun t => decide (e ∈ triFaces t))

theorem triFaces_nodup {t : Tri} (h : t.1 < t.2.1 ∧ t.2.1 < t.2.2) : (triFaces t).Nodup := by
  simp only [triFaces, List.nodup_cons, List.mem_cons, List.not_mem_nil, Prod.mk.injEq]
  simp
  omega

/-- The edges of a complex that lie on a given triangle are exactly its three faces. -/
theorem Complex.filter_faces_perm (X : Complex) {t : Tri} (ht : t ∈ X.tris) :
    (X.edges.filter (fun e => decide (e ∈ triFaces t))).Perm (triFaces t) := by
  rw [List.perm_ext_iff_of_nodup (X.edges_nodup.filter _) (triFaces_nodup (X.tri_lt t ht))]
  intro e
  simp only [List.mem_filter, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨X.tri_faces t ht e h, h⟩⟩

/-- **Double counting.** A weight summed over the faces of all triangles is the weight summed over
all edges with multiplicity `triCount`. -/
theorem Complex.double_count (X : Complex) (g : Edge → Nat) :
    nsum X.tris (fun t => nsum (triFaces t) g)
      = nsum X.edges (fun e => g e * triCount X.tris e) := by
  have h1 : nsum X.tris (fun t => nsum (triFaces t) g)
      = nsum X.tris (fun t => nsum X.edges (fun e => if decide (e ∈ triFaces t) then g e else 0)) :=
    nsum_congr (fun t ht => by rw [← nsum_filter, nsum_perm (X.filter_faces_perm ht)])
  rw [h1, nsum_comm]
  apply nsum_congr
  intro e _
  exact nsum_mul_ite _ _ _

end SimplicialTopology
