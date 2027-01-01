import RamseyWords
import EuclideanPairs

/- Pull back finite colorings along finite realizations of the letters.
   Rado selection gives a single coloring of words. The dimension for any
   finite family of words comes from padding to its maximum length. -/

namespace OAI.EuclideanRamsey
noncomputable section

variable {E : Type} {s d : ℕ}

private def pack {ι : Type} [Fintype ι] (p : ι → ℝ) : Space (Fintype.card ι) :=
  WithLp.toLp 2 fun i => p ((Fintype.equivFin ι).symm i)

private theorem pack_sq {ι : Type} [Fintype ι] (p q : ι → ℝ) :
    dist (pack p) (pack q) ^ 2 = ∑ i, dist (p i) (q i) ^ 2 := by
  rw [PiLp.dist_sq_eq_of_L2]
  exact Fintype.sum_equiv (Fintype.equivFin ι).symm _ _ (fun _ => rfl)

/-- Squared distance of finitely supported real sequences. -/
def finiteSq (x y : ℕ →₀ ℝ) : ℝ := (x - y).sum (fun _ a => a ^ 2)

theorem finite_letters (S : Finset (ℕ →₀ ℝ)) :
    ∃ (D : ℕ) (z : (ℕ →₀ ℝ) → Space D), ∀ x ∈ S, ∀ y ∈ S,
      dist (z x) (z y) ^ 2 = finiteSq x y := by
  let U := S.biUnion Finsupp.support
  refine ⟨Fintype.card U, fun x => pack (fun i : U => x i), ?_⟩
  intro x hx y hy
  have hs : (x-y).support ⊆ U := Finsupp.support_sub.trans (Finset.union_subset
    (Finset.subset_biUnion_of_mem Finsupp.support hx)
    (Finset.subset_biUnion_of_mem Finsupp.support hy))
  rw [pack_sq, finiteSq, Finsupp.sum_of_support_subset _ hs _ (by simp)]
  simp only [Real.dist_eq, sq_abs, Finsupp.sub_apply]
  exact Finset.sum_attach U (fun i => (x i - y i) ^ 2)

/-- Each pair of rows has equal length and the expected sum of letter costs. -/
theorem word_cost {dist2 : E → E → ℝ} {shape : Fin s → Fin s → ℝ}
    (hd : ∀ x, dist2 x x = 0) {z : Fin s → FreeMonoid E} {t : ℝ}
    (h : WeightedWord dist2 shape z t) (i j : Fin s) :
    (z i).toList.length = (z j).toList.length ∧
    (List.zipWith dist2 (z i).toList (z j).toList).sum = t * shape i j := by
  induction h with
  | common x =>
    refine ⟨rfl, ?_⟩
    suffices ∀ l : List E, (List.zipWith dist2 l l).sum = 0 by simpa using this x.toList
    intro l
    induction l <;> simp_all
  | copy f t hf => simp [hf]
  | mul hf hg ihf ihg =>
    simp only [FreeMonoid.toList_mul, List.length_append, List.zipWith_append ihf.1,
      List.sum_append, ihf.1, ihg.1, ihf.2, ihg.2, add_mul, and_self]

private def block {D : ℕ} (z : E → Space D) (l : List E) (i : ℕ) : Space D :=
  (l[i]?).elim 0 z

private theorem block_cost {D : ℕ} (dist2 : E → E → ℝ) (z : E → Space D)
    (L : ℕ) (l m : List E) (hl : l.length ≤ L) (he : l.length = m.length)
    (hz : ∀ a ∈ l, ∀ b ∈ m, dist (z a) (z b) ^ 2 = dist2 a b) :
    (∑ i : Fin L, dist (block z l i) (block z m i) ^ 2) =
      (List.zipWith dist2 l m).sum := by
  induction L generalizing l m with
  | zero =>
    have hn : l = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl)
    simp [hn]
  | succ L ih =>
    cases l with
    | nil =>
      have hm : m = [] := List.length_eq_zero_iff.mp he.symm
      simp [hm]
    | cons a l =>
      cases m with
      | nil => simp at he
      | cons b m =>
        simp only [List.length_cons, Nat.succ_le_succ_iff, Nat.succ.injEq] at hl he
        rw [Fin.sum_univ_succ, List.zipWith_cons_cons, List.sum_cons]
        apply congrArg₂ (· + ·)
        · exact hz a (by simp) b (by simp)
        · exact ih l m hl he (fun u hu v hv => hz u (List.mem_cons_of_mem _ hu) v
            (List.mem_cons_of_mem _ hv))

private def vector {D : ℕ} (z : E → Space D) (L : ℕ) (l : List E) :
    Option (Fin L × Fin D) → ℝ
  | none => 0
  | some (i,j) => block z l i j

private theorem vector_cost {D : ℕ} (z : E → Space D) (L : ℕ) (l m : List E) :
    dist (pack (vector z L l)) (pack (vector z L m)) ^ 2 =
      ∑ i : Fin L, dist (block z l i) (block z m i) ^ 2 := by
  rw [pack_sq, Fintype.sum_option, Fintype.sum_prod_type]
  simp only [vector, dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_add]
  exact Finset.sum_congr rfl fun i _ => (PiLp.dist_sq_eq_of_L2 _ _).symm

private theorem word_realization (dist2 : E → E → ℝ)
    (hE : ∀ S : Finset E, ∃ (D : ℕ) (z : E → Space D), ∀ x ∈ S, ∀ y ∈ S,
      dist (z x) (z y) ^ 2 = dist2 x y)
    (T : Finset (FreeMonoid E)) :
    ∃ (D : ℕ) (_ : 1 ≤ D) (p : FreeMonoid E → Space D),
      ∀ l ∈ T, ∀ m ∈ T, l.toList.length = m.toList.length →
        dist (p l) (p m) ^ 2 = (List.zipWith dist2 l.toList m.toList).sum := by
  classical
  let U := T.biUnion (fun l => l.toList.toFinset)
  let L := T.sup (fun l => l.toList.length)
  obtain ⟨D,z,hz⟩ := hE U
  refine ⟨Fintype.card (Option (Fin L × Fin D)), Fintype.card_pos,
    fun l => pack (vector z L l.toList), ?_⟩
  intro l hl m hm he
  rw [vector_cost]
  apply block_cost _ _ _ _ _ (Finset.le_sup (f := fun w => w.toList.length) hl) he
  intro a ha b hb
  exact hz a (Finset.mem_biUnion.mpr ⟨l,hl,List.mem_toFinset.mpr ha⟩)
    b (Finset.mem_biUnion.mpr ⟨m,hm,List.mem_toFinset.mpr hb⟩)

theorem ramsey_of_word (a : Fin s → Space d) (dist2 : E → E → ℝ)
    (hE : ∀ S : Finset E, ∃ (D : ℕ) (z : E → Space D), ∀ x ∈ S, ∀ y ∈ S,
      dist (z x) (z y) ^ 2 = dist2 x y)
    (hw : ∀ r : ℕ, 2 ≤ r → ∀ c : FreeMonoid E → Fin r, ∃ z,
      WeightedWord dist2 (fun i j => dist (a i) (a j) ^ 2) z 1 ∧
        ∃ k : Fin r, ∀ i, c (z i) = k) :
    Ramsey a := by
  classical
  intro r hr
  by_contra h
  push Not at h
  have hd (x : E) : dist2 x x = 0 := by
    obtain ⟨_,_,hx⟩ := hE {x}
    simpa using (hx x (by simp) x (by simp)).symm
  choose D hD p hp using word_realization dist2 hE
  choose c hc using fun T => h (D T) (hD T)
  obtain ⟨χ,hχ⟩ := Finset.rado_selection (β := fun _ => Fin r)
    (fun T z => c T (p T z))
  obtain ⟨z,hz,k,hk⟩ := hw r hr χ
  obtain ⟨T,hT,ht⟩ := hχ (Finset.univ.image z)
  have hm (i : Fin s) : z i ∈ Finset.univ.image z := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hcongr : Congruent a (fun i => p T (z i)) := by
    intro i j
    obtain ⟨he,hs⟩ := word_cost hd hz i j
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [hp T _ (hT (hm i)) _ (hT (hm j)) he, hs, one_mul]
  obtain ⟨i,hi⟩ := hc T _ hcongr k
  exact hi ((ht _ (hm i)).symm.trans (hk i))

end
end OAI.EuclideanRamsey
