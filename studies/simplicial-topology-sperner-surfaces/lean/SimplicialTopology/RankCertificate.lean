import SimplicialTopology.SurfaceTheory

/-!
# Certified ranks and Betti numbers modulo two

The rank of a boundary map is pinned from both sides: chains whose boundaries
are in echelon form bound it from below, and cycles in echelon form bound it
from above through rank and nullity.
-/

namespace SimplicialTopology

open Lean.Grind (Field)

section Echelon

variable {K : Type} [Field K] {σ τ : Type}

/-- Vectors with pivots: every vector is nonzero at its pivot, and all later ones vanish there. -/
def Echelon : List ((σ → K) × σ) → Prop
  | [] => True
  | (v, p) :: r => v p ≠ 0 ∧ (∀ w ∈ r, w.1 p = 0) ∧ Echelon r

/-- The vectors of an echelon list are independent. -/
theorem echelon_indep : ∀ (E : List ((σ → K) × σ)), Echelon E → ∀ x : Nat → K,
    (∀ s, lincomb (List.range E.length) x (fun j => (E.map (·.1)).getD j (fun _ => 0)) s = 0) →
    ∀ j ∈ List.range E.length, x j = 0
  | [], _, _, _ => by simp
  | (v, p) :: r, ⟨hp, h0, hr⟩, x, hx => by
    have split : ∀ s, x 0 * v s + lincomb (List.range r.length) (fun j => x (j + 1))
        (fun j => (r.map (·.1)).getD j (fun _ => 0)) s = 0 := by
      intro s
      have h := hx s
      unfold lincomb at h ⊢
      rw [List.length_cons, List.range_succ_eq_map, lsum_cons, lsum_map] at h
      exact h
    have hz : lincomb (List.range r.length) (fun j => x (j + 1))
        (fun j => (r.map (·.1)).getD j (fun _ => 0)) p = 0 := by
      apply lsum_eq_zero
      intro j hj
      rw [List.mem_range] at hj
      have : (r.map (·.1)).getD j (fun _ => 0) p = 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]
        exact h0 _ (List.getElem_mem hj)
      show x (j + 1) * (r.map (·.1)).getD j (fun _ => 0) p = 0
      rw [this]; grind
    have hx0 : x 0 = 0 := by
      have h := split p
      rw [hz] at h
      have := Field.mul_inv_cancel hp
      grind
    have ih := echelon_indep r hr (fun j => x (j + 1)) (fun s => by
      have h := split s
      rw [hx0] at h; grind)
    intro j hj
    cases j with
    | zero => exact hx0
    | succ j =>
      rw [List.length_cons, List.mem_range] at hj
      exact ih j (List.mem_range.2 (by omega))

/-- An echelon list inside a space is no longer than the dimension of the space. -/
theorem echelon_le {Z : (σ → K) → Prop} {d : Nat} (hd : HasDim (IsZero (K := K)) Z d)
    {E : List ((σ → K) × σ)} (hE : Echelon E) (hm : ∀ w ∈ E, Z w.1) : E.length ≤ d := by
  obtain ⟨ι, J, v, hb, rfl⟩ := hd
  have := hb.length_le isZero_isSub (J' := List.range E.length)
    (w := fun j => (E.map (fun w => w.1)).getD j (fun _ => 0)) List.nodup_range
    (fun j hj => by
      rw [List.mem_range] at hj
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj]
      exact hm _ (List.getElem_mem hj))
    (fun x hx => echelon_indep E hE x (fun s => hx s))
  rwa [List.length_range] at this

/-- **Exact rank from two echelon lists.** -/
theorem rank_exact {T : (σ → K) → (τ → K)} (hT : IsLin T) [DecidableEq σ] {L : List σ}
    (hL : L.Nodup) {N : List τ} (hN : ∀ z, Supported N (T z)) {A : List ((τ → K) × τ)}
    {B : List ((σ → K) × σ)} (hA : Echelon A) (hAm : ∀ w ∈ A, ImOn T (Supported L) w.1)
    (hB : Echelon B) (hBm : ∀ w ∈ B, KerOn T (Supported L) w.1)
    (hc : A.length + B.length = L.length) : rankOn K T L = A.length := by
  have hS := supported_isSub (K := K) L
  have h1 : HasDim IsZero (ImOn T (Supported L)) (rankOn K T L) :=
    hasDim_qdim isZero_isSub N (by rintro _ ⟨z, _, rfl⟩; exact hN z)
  have h2 := hasDim_qdim (Z := KerOn T (Supported L)) isZero_isSub L (fun _ h => h.1)
  have h3 := rank_nullity hT L hS (fun _ h => h) h2 h1 (hasDim_supported hL)
  have h4 := echelon_le h1 hA hAm
  have h5 := echelon_le h2 hB hBm
  omega

end Echelon

/-! ## Chains modulo two given by lists of cells -/

section Cells

variable {σ τ : Type} [DecidableEq σ]

/-- The chain that sums the listed cells. -/
def cellSum (cs : List σ) (s : σ) : F2 := lsum cs (fun a => ind s a)

/-- Its boundary, computed cell by cell. -/
def cellBd (inc : σ → τ → F2) (cs : List σ) (t : τ) : F2 := lsum cs (fun a => inc a t)

theorem cellSum_supported {L cs : List σ} (h : ∀ a ∈ cs, a ∈ L) :
    Supported L (cellSum cs) := fun s hs =>
  lsum_eq_zero (fun a ha => ind_ne (fun h' => hs (by rw [h']; exact h a ha)))

theorem cellBd_eq {L cs : List σ} (hL : L.Nodup) (h : ∀ a ∈ cs, a ∈ L) (inc : σ → τ → F2) :
    (fun t => lsum L (fun s => cellSum cs s * inc s t)) = cellBd inc cs := by
  funext t
  unfold cellSum cellBd
  have h1 : lsum L (fun s => lsum cs (fun a => ind s a) * inc s t)
      = lsum L (fun s => lsum cs (fun a => ind s a * inc s t)) :=
    lsum_congr (fun s _ => (lsum_mul_right _ _ _).symm)
  rw [h1, lsum_comm]
  exact lsum_congr (fun a ha => lsum_ind hL (h a ha) (fun s => inc s t))

/-- Echelon test for a list of functions with pivots. -/
def echelonB (f : List σ → τ → F2) : List (List σ × τ) → Bool
  | [] => true
  | (c, p) :: r => f c p != 0 && r.all (fun w => f w.1 p == 0) && echelonB f r

omit [DecidableEq σ] in
theorem echelonB_sound (f : List σ → τ → F2) : ∀ W : List (List σ × τ), echelonB f W = true →
    Echelon (W.map (fun w => (f w.1, w.2)))
  | [], _ => trivial
  | (c, p) :: r, h => by
    rw [echelonB, Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true, bne_iff_ne] at h
    refine ⟨h.1.1, ?_, echelonB_sound f r h.2⟩
    intro w hw
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hw
    exact beq_iff_eq.1 (h.1.2 u hu)

/-- Both lists of a rank certificate: images in echelon form, then cycles in echelon form. -/
def rankB (inc : σ → τ → F2) (N : List τ) (A : List (List σ × τ)) (B : List (List σ × σ)) : Bool :=
  echelonB (cellBd inc) A && echelonB cellSum B &&
    B.all (fun w => N.all (fun t => cellBd inc w.1 t == 0))

theorem rankB_sound {inc : σ → τ → F2} {L : List σ} {N : List τ} (hL : L.Nodup)
    (hN : ∀ s ∈ L, ∀ t, t ∉ N → inc s t = 0) {A : List (List σ × τ)} {B : List (List σ × σ)}
    (hA : ∀ w ∈ A, ∀ a ∈ w.1, a ∈ L) (hB : ∀ w ∈ B, ∀ a ∈ w.1, a ∈ L)
    (h : rankB inc N A B = true) (hc : A.length + B.length = L.length) :
    rankOn F2 (fun (z : σ → F2) (t : τ) => lsum L (fun s => z s * inc s t)) L = A.length := by
  rw [rankB, Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true] at h
  have hsupp : ∀ z : σ → F2, Supported N (fun t => lsum L (fun s => z s * inc s t)) := by
    intro z t ht
    exact lsum_eq_zero (fun s hs => by rw [hN s hs t ht]; grind)
  have := rank_exact (T := fun (z : σ → F2) (t : τ) => lsum L (fun s => z s * inc s t))
    (sumMap_isLin L inc) hL hsupp (echelonB_sound _ A h.1.1)
    (by
      intro w hw
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hw
      exact ⟨cellSum u.1, cellSum_supported (hA u hu), cellBd_eq hL (hA u hu) inc⟩)
    (echelonB_sound _ B h.1.2)
    (by
      intro w hw
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hw
      refine ⟨cellSum_supported (hB u hu), fun t => ?_⟩
      show (fun t => lsum L (fun s => cellSum u.1 s * inc s t)) t = 0
      rw [cellBd_eq hL (hB u hu) inc]
      by_cases ht : t ∈ N
      · exact beq_iff_eq.1 (List.all_eq_true.1 (h.2 u hu) t ht)
      · exact lsum_eq_zero (fun a ha => hN a (hB u hu a ha) t ht))
    (by simpa using hc)
  simpa using this

end Cells

end SimplicialTopology
