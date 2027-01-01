import RamseyWords

/- From simultaneous free group endpoints to actual monochromatic words,
   using a minimal compact left ideal and a combinatorial line. -/

namespace OAI.EuclideanRamsey
noncomputable section
open Filter

private theorem corner_idempotent {M : Type} [Semigroup M] [TopologicalSpace M]
    [CompactSpace M] [T2Space M] [Nonempty M] (hr : ∀ x : M, Continuous (· * x)) :
    ∃ p : M, p * p = p ∧ ∀ y : M, y * p = y → ∃ z : M, z * y = p := by
  let L : Set (Set M) := {J | IsClosed J ∧ J.Nonempty ∧ ∀ y ∈ J, ∀ x : M, x * y ∈ J}
  have lower (D : Set (Set M)) (hD : D ⊆ L) (hc : IsChain (· ⊆ ·) D) :
      ∃ J ∈ L, ∀ I ∈ D, J ⊆ I := by
    refine ⟨⋂₀ D, ⟨isClosed_sInter (fun I h => (hD h).1), ?_, ?_⟩,
      fun I h => Set.sInter_subset_of_mem h⟩
    · rcases D.eq_empty_or_nonempty with he|hne
      · rw [he, Set.sInter_empty]
        exact Set.univ_nonempty
      · have := hne.coe_sort
        have hrev : IsChain (fun a b => a ⊇ b) D := hc.symm
        exact IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed
          hrev.directedOn (fun _ h => (hD h).2.1)
          (fun _ h => (hD h).1.isCompact) (fun _ h => (hD h).1)
    · intro y hy x
      exact Set.mem_sInter.mpr fun I h => (hD h).2.2 y (Set.mem_sInter.mp hy I h) x
  obtain ⟨J,hJ⟩ := zorn_superset L lower
  obtain ⟨hcl,hne,hleft⟩ := hJ.prop
  obtain ⟨p,hp,hpp⟩ := exists_idempotent_in_compact_subsemigroup hr J hne hcl.isCompact
    (fun x _ y hy => hleft y hy x)
  refine ⟨p,hpp,?_⟩
  intro y hy
  have hyJ : y ∈ J := hy ▸ hleft p hp y
  have hrange : Set.range (· * y) = J := by
    apply hJ.eq_of_subset
    · refine ⟨(isCompact_range (hr y)).isClosed, Set.range_nonempty _, ?_⟩
      rintro _ ⟨a,rfl⟩ b
      exact ⟨b * a,mul_assoc _ _ _⟩
    · rintro _ ⟨a,rfl⟩
      exact hleft y hyJ a
  exact show p ∈ Set.range (· * y) from hrange.symm ▸ hp

private theorem lift_to_corner {M E : Type} [Semigroup M] [TopologicalSpace M]
    [CompactSpace M] [T2Space M] [Nonempty M] (hr : ∀ x : M, Continuous (· * x))
    (X : E → M) :
    ∃ (p : M) (ψ : FreeGroup E → M),
      (∀ a b, ψ (a * b) = ψ a * ψ b) ∧ ∀ e, ψ (FreeGroup.of e) = p * X e * p := by
  obtain ⟨p,hpp,hinv⟩ := corner_idempotent hr
  let K := {a : M // a * p = a ∧ p * a = a}
  let : One K := ⟨⟨p,hpp,hpp⟩⟩
  let : Mul K := ⟨fun a b => ⟨a.val * b.val, by rw [mul_assoc,b.prop.1],
    by rw [← mul_assoc,a.prop.2]⟩⟩
  let wrap (x : M) : K := ⟨p * x * p, by rw [mul_assoc (p * x),hpp],
    by rw [← mul_assoc,← mul_assoc,hpp]⟩
  have inv (a : K) : ∃ b : K, b * a = 1 := by
    obtain ⟨z,hz⟩ := hinv a.val a.prop.1
    refine ⟨wrap z,Subtype.ext ?_⟩
    change p * z * p * a.val = p
    rw [mul_assoc (p * z),a.prop.2,mul_assoc,hz,hpp]
  let : Inv K := ⟨fun a => (inv a).choose⟩
  let : Group K := Group.ofLeftAxioms (fun a b c => Subtype.ext (mul_assoc a.val b.val c.val))
    (fun a => Subtype.ext a.prop.2) (fun a => (inv a).choose_spec)
  let φ : FreeGroup E →* K := FreeGroup.lift (fun e => wrap (X e))
  refine ⟨p,fun a => (φ a).val,fun a b => congrArg Subtype.val (map_mul φ a b),?_⟩
  intro e
  simp only [φ, FreeGroup.lift_apply_of]
  rfl

attribute [local instance] Ultrafilter.mul Ultrafilter.semigroup

variable {E : Type} {s : ℕ} {dist2 : E → E → ℝ} {shape : Fin s → Fin s → ℝ}

private def Realizes (dist2 : E → E → ℝ) (shape : Fin s → Fin s → ℝ)
    (q : Fin s → Ultrafilter (FreeMonoid E)) (t : ℝ) : Prop :=
  ∀ B : Fin s → FreeMonoid E → Prop, (∀ i, ∀ᶠ x in q i, B i x) →
    ∃ z, WeightedWord dist2 shape z t ∧ ∀ i, B i (z i)

private theorem realizes_common (p : Ultrafilter (FreeMonoid E)) :
    Realizes dist2 shape (fun _ => p) 0 := by
  intro B hB
  have h : ∀ᶠ x in p, ∀ i, B i x := eventually_all.mpr hB
  obtain ⟨x,hx⟩ := h.exists
  exact ⟨fun _ => x, .common x, hx⟩

private theorem realizes_copy (f : Fin s → E) (t : ℝ)
    (h : ∀ i j, dist2 (f i) (f j) = t * shape i j) :
    Realizes dist2 shape (fun i => pure (FreeMonoid.of (f i))) t := by
  intro B hB
  refine ⟨_, .copy f t h, ?_⟩
  intro i
  simpa only [Ultrafilter.coe_pure, eventually_pure] using hB i

private theorem realizes_mul {p q : Fin s → Ultrafilter (FreeMonoid E)} {t u : ℝ}
    (hp : Realizes dist2 shape p t) (hq : Realizes dist2 shape q u) :
    Realizes dist2 shape (fun i => p i * q i) (t+u) := by
  intro B hB
  obtain ⟨a,ha,hBa⟩ := hp (fun i x => ∀ᶠ y in q i, B i (x * y))
    (fun i => (Ultrafilter.eventually_mul _ _ (B i)).mp (hB i))
  obtain ⟨b,hb,hBb⟩ := hq (fun i y => B i (a i * y)) hBa
  exact ⟨_, .mul ha hb, hBb⟩

private theorem realizes_path (p : Ultrafilter (FreeMonoid E))
    (ψ : FreeGroup E → Ultrafilter (FreeMonoid E))
    (hmul : ∀ a b, ψ (a * b) = ψ a * ψ b)
    (hof : ∀ e, ψ (FreeGroup.of e) = p * pure (FreeMonoid.of e) * p)
    {w : Fin s → FreeGroup E} {t : ℝ} (hw : WeightedPath dist2 shape w t) :
    Realizes dist2 shape (fun i => ψ (w i)) t := by
  induction hw with
  | common x => exact realizes_common _
  | copy f t _ h =>
    have h0 := realizes_common (shape := shape) (dist2 := dist2) p
    simpa only [hof, zero_add, add_zero] using
      realizes_mul (realizes_mul h0 (realizes_copy f t h)) h0
  | mul _ _ ih ig =>
    simpa only [hmul] using realizes_mul ih ig

private theorem line_path {ι : Type} (l : Combinatorics.Line (Fin s) ι)
    (A : List ι) {w : Fin s → FreeGroup E} {t : ℝ} (hw : WeightedPath dist2 shape w t) :
    WeightedPath dist2 shape (fun i => (A.map fun j => w (l i j)).prod)
      (((A.filter fun j => (l.idxFun j).isNone).length : ℝ) * t) := by
  induction A with
  | nil => simpa using (WeightedPath.common (shape := shape) (dist2 := dist2) 1)
  | cons j A ih =>
    cases hj : l.idxFun j with
    | none =>
      simpa [hj, add_mul, add_comm] using WeightedPath.mul hw ih
    | some a =>
      simpa [hj] using WeightedPath.mul (.common (w a)) ih

private theorem large_color {r : ℕ} (c : FreeMonoid E → Fin r)
    (p : Ultrafilter (FreeMonoid E)) : ∃ k, ∀ᶠ x in p, c x = k := by
  apply Ultrafilter.eventually_exists_iff.mp
  exact Eventually.of_forall fun x => ⟨c x,rfl⟩

/-- Pick a free group endpoint before coloring the Hales-Jewett cube.
    Its path can then be selected after the number of variable positions
    is known. Realization in the corner gives ordinary words of weight one. -/
theorem word_ramsey (dist2 : E → E → ℝ) (shape : Fin s → Fin s → ℝ)
    (h : Endpoints dist2 shape) (r : ℕ) (c : FreeMonoid E → Fin r) :
    ∃ z, WeightedWord dist2 shape z 1 ∧ ∃ k : Fin r, ∀ i, c (z i) = k := by
  obtain ⟨p,ψ,hmul,hof⟩ := lift_to_corner Ultrafilter.continuous_mul_left
    (fun e : E => (pure (FreeMonoid.of e) : Ultrafilter (FreeMonoid E)))
  obtain ⟨ι,fi,hHJ⟩ := Combinatorics.Line.exists_mono_in_high_dimension (Fin s) (Fin r)
  let A : List ι := Finset.univ.toList
  obtain ⟨w,hw⟩ := h (A.length + 1) (Nat.succ_pos _)
  let W (u : ι → Fin s) := (A.map fun j => w (u j)).prod
  choose color hcolor using fun u : ι → Fin s => large_color c (ψ (W u))
  obtain ⟨l,k,hk⟩ := hHJ color
  let t := (A.filter fun j => (l.idxFun j).isNone).length
  have ht : 1 ≤ t := by
    obtain ⟨j,hj⟩ := l.proper
    apply List.length_pos_of_mem (a := j)
    simp [A,hj]
  have hle : t ≤ A.length + 1 :=
    (List.length_filter_le _ _).trans (Nat.le_succ _)
  have hpath : WeightedPath dist2 shape (fun i => W (l i)) 1 := by
    have h0 : (t : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt ht)
    have hline := line_path l A (hw t ht hle)
    change WeightedPath dist2 shape (fun i => W (l i)) ((t : ℝ) * (1 / t)) at hline
    rwa [mul_div_cancel₀ _ h0] at hline
  have colors (i : Fin s) : ∀ᶠ x in ψ (W (l i)), c x = k := by
    rw [← hk i]
    exact hcolor _
  obtain ⟨z,hz,hc⟩ := realizes_path p ψ hmul hof hpath (fun _ x => c x = k) colors
  exact ⟨z,hz,k,hc⟩

end
end OAI.EuclideanRamsey
